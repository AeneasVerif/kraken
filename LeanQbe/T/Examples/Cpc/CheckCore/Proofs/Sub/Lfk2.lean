/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LfkScale
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit

/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 2 (`Sub.Lfk2`)

FrameCalc `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) WP proof for `cpc_match_lfk_atom` (`cpc_match_lfk_atom_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit


/-! ## 2. Pure BitVec & Join Helpers -/

public theorem bv64_sub_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 62) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_neg_toInt_exact {a : BitVec 64}
    (hlo : -(2 ^ 62 : Int) < a.toInt) (hhi : a.toInt < 2 ^ 62) :
    (-a).toInt = -a.toInt := by
  rw [BitVec.toInt_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)

public theorem bv64_gt_neg52 {x : BitVec 64}
    (h : BitVec.sle x (-4503599627370496#64) = false) : -0x10000000000000 < x.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ x.toInt ≤ -4503599627370496 at h; omega

public theorem bv64_lt_pos52 {x : BitVec 64}
    (h : BitVec.sle 4503599627370496#64 x = false) : x.toInt < 0x10000000000000 := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ 4503599627370496 ≤ x.toInt at h; omega

public theorem wp_join_grp_m2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m')
    (hentry : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc
  exact hentry J fun xs m' hp => hc.1 xs m' (hbody xs m' hp)

public theorem wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_m2 (fun xs m' => m' = m ∧ P xs)
    (fun xs _ ⟨h, hp⟩ => h ▸ hbody xs hp)
    (fun J hJ => hentry J fun xs hp => hJ xs m ⟨rfl, hp⟩)

/-! ## 3. Shared Call/Load Wrappers -/

public theorem wp_call_aux_rd64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop}
    (hm : (bytes base bs ⋆ R) m)
    (hsub : aBase.val = base + BitVec.ofNat 64 baseByte)
    (hfit : base.toNat + bs.length < 2 ^ 64)
    (hbnd : baseByte + aOff.val.toNat + 8 ≤ bs.length)
    (hk : wp Γ Q X (k (auxRd64 bs (baseByte + aOff.val.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_aux_rd64" (aBase, aOff, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hAux64 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩

public theorem wp_hyp_rd64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {certPtr hypPtr : BitVec 64} {cert hypBs : List UInt8} {auxOff : Nat}
    {R_hyp R : Mem 64 → Prop} {aHyp aOff : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (haHyp : aHyp.val = hypPtr)
    (hhypCase :
      (hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
      (∃ hypOff : Nat, R_hyp = emp ∧
        hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
        auxOff + hypOff + hypBs.length ≤ cert.length ∧
        hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length))
    (hm : (bytes certPtr cert ⋆ R_hyp ⋆ R) m)
    (hbnd : aOff.val.toNat + 8 ≤ hypBs.length)
    (hk : wp Γ Q X (k (auxRd64 hypBs aOff.val.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_aux_rd64" (aHyp, aOff, ()) k) m := by
  rcases hhypCase with ⟨hhypFit, rfl⟩ | ⟨hypOff, rfl, hptrEq, hlenLe, hslice⟩
  · have hmH : (bytes hypPtr hypBs ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
    refine wp_call_aux_rd64 hAux64 0 hmH (by rw [haHyp]; simp) hhypFit (by omega) ?_
    simpa only [Nat.zero_add] using hk
  · have hmC : (bytes certPtr cert ⋆ (emp ⋆ R)) m := sep_cast hm (by rw [sep_assoc])
    refine wp_call_aux_rd64 hAux64 (auxOff + hypOff) hmC (by rw [haHyp, hptrEq])
      hcertFit (by omega) ?_
    have hrdEq : auxRd64 hypBs aOff.val.toNat =
        auxRd64 cert (auxOff + hypOff + aOff.val.toNat) := by
      conv => lhs; rw [hslice]
      rw [auxRd64_take hbnd, auxRd64_drop]
    rwa [← hrdEq]

public theorem wp_call_node_spack {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hdag : RawDagFramed true aIn0.val in0 aCert.val cert)
    (hm : (bytes aIn0.val in0 ⋆ bytes aCert.val cert ⋆ R) m)
    (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hsid : (rawNodeRec in0 cert aNid.val.toNat).sort_id.toNat < rawSortBound true in0 cert)
    (hk : wp Γ Q X (k (rawNodeSpack in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_spack" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  have hmB : (cpcBufs true aIn0.val in0 aCert.val cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  exact hSpack _ m _ X ⟨true, in0, cert, R, hdag, hnid, hsid, hmB, hk⟩

public theorem wp_call_node_addr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (haIn0 : aIn0.val = p0) (haCert : aCert.val = pC)
    (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hk : wp Γ Q X (k (rawNodeAddr p0 pC in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  have hmB : (cpcBufs true p0 in0 pC cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hAddr _ m _ X ⟨true, in0, cert, R, hdag, hnid, hmB, hk⟩

public theorem wp_load_nr_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a0) m) : wp Γ Q X (.load i32 a k) m := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_zero rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert nid).slice_a0 hk

public theorem wp_load_nr_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid + 4#64)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a1) m) : wp Γ Q X (.load i32 a k) m := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_off 4 rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert nid).slice_a1 hk

public theorem wp_load_nr_op_ar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid + 8#64)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).op_ar) m) : wp Γ Q X (.load i32 a k) m := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_off 8 rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (rawNodeRec in0 cert nid).slice_op_ar hk

/-! ## 4. `cpc_match_lfk_atom_wp` (`NoDtTesterNodes` & `.qfBasic`) -/

public theorem cmp_rhs_sort_of_rawDagCtx {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) (har : nr.ar = .inline2)
    {op : NodeOp} (ho : nr.op = op.toUInt16)
    (hcmp : op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt ∨
      op = .realLe ∨ op = .realLt ∨ op = .realGe ∨ op = .realGt ∨ op = .eq) :
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat := by
  have hneT : op ≠ .dtTester := by rintro rfl; simp at hcmp
  have hneU : nr.op ≠ NodeOp.dtTester.toUInt16 := by
    rw [ho]; intro h; apply hneT; have h1 := congrArg NodeOp.ofUInt16? h
    rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1; exact Option.some.inj h1
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, _syR, pref, info, hpsz, hpS, _, hvnM⟩
  have hv : validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid)
      ((⟨p, c⟩ : DagView).litsForNode nid) sorts syms pref nr = some info := by
    cases wfMode with
    | qfBasic => exact hvnM
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvnM
      by_cases hS : nr.sortId.toNat < sorts.size
      · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16, har]
          at hvnM
        have hneB : (op == .dtTester) = false := by cases op <;> first | exact (hneT rfl).elim | rfl
        simpa only [hneB, Bool.false_eq_true, ↓reduceIte] using hvnM
      · simp [hS] at hvnM
  rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har with
    ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · exact absurd hbad hneU
  have h0P : nr.a0.toNat < pref.size := by omega
  have h1P : nr.a1.toNat < pref.size := by omega
  unfold validateNodeRec? at hv
  by_cases hS : nr.sortId.toNat < sorts.size
  · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, ho, NodeOp.ofUInt16?_toUInt16, har] at hv
    rcases hcmp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [isNonOpNodeTag] at hv
      simp only [Bool.false_or] at hv
      split at hv
      · contradiction
      · split at hv
        · rename_i hchk
          unfold checkOpTypingB at hchk
          simp only [List.map_cons, List.map_nil, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true,
            Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
          rw [hpS nr.a0.toNat h0P, hpS nr.a1.toNat h1P] at hchk
          first | exact hchk.1.2.trans hchk.1.1.symm | exact hchk.1
        · contradiction)
  · simp [hS] at hv

public theorem gd_eq_m2 {α : Type} (l : List α) (i : Nat) (x d : α) (hi : i < l.length) :
    (l.set i x).getD i d = x := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

public theorem gd_ne_m2 {α : Type} (l : List α) (i j : Nat) (x d : α) (hne : i ≠ j) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem map_set {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ _ => simp [ih]

private theorem gd_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl

private theorem foldl_add_init {R α : Type} [RealField R] (f : α → R) :
    ∀ (xs : List α) (init d : R),
      xs.foldl (fun s x => s + f x) (init + d) = xs.foldl (fun s x => s + f x) init + d
  | [], _, _ => rfl
  | x :: xs, init, d => by
    simp only [List.foldl_cons]
    rw [show init + d + f x = (init + f x) + d by
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm d (f x),
        ← Lean.Grind.AddCommMonoid.add_assoc], foldl_add_init f xs (init + f x) d]

private theorem foldl_cgr {R : Type} [RealField R] {f g : Nat → R} :
    ∀ {n : Nat} (init : R), (∀ j < n, f j = g j) →
      (List.range n).foldl (fun s j => s + f j) init =
        (List.range n).foldl (fun s j => s + g j) init
  | 0, _, _ => rfl
  | m + 1, init, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil, foldl_cgr init (fun j hj => h j (by omega)), h m (by omega)]

private theorem foldl_zero_all {R : Type} [RealField R] {f : Nat → R} :
    ∀ {n : Nat}, (∀ j < n, f j = 0) → (List.range n).foldl (fun s j => s + f j) (0 : R) = 0
  | 0, _ => rfl
  | m + 1, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_zero_all (fun j hj => h j (by omega)), h m (by omega),
      Lean.Grind.AddCommMonoid.add_zero]

private theorem foldl_add_at {R : Type} [RealField R] (g : Nat → R) :
    ∀ (n k0 : Nat) (init δ : R), k0 < n →
      (List.range n).foldl (fun s k => s + if k = k0 then g k + δ else g k) init =
        (List.range n).foldl (fun s k => s + g k) init + δ
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k0, init, δ, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hkm : k0 = m
    · subst hkm; rw [foldl_cgr (g := g) init (fun k hk' => by simp [show k ≠ k0 by omega])]
      simp only [↓reduceIte, Lean.Grind.AddCommMonoid.add_assoc]
    · rw [foldl_add_at g m k0 init δ (by omega)]; simp only [Ne.symm hkm, ↓reduceIte]
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm δ (g m),
        ← Lean.Grind.AddCommMonoid.add_assoc]

private theorem laer_z {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int} {d : Int}
    (h0 : 0 < acc.length) :
    linAccEvalReal varVal (acc.set 0 (acc.getD 0 0 + d)) =
      linAccEvalReal varVal acc + RealField.ofInt d := by
  unfold linAccEvalReal; rw [List.length_set, gd_eq_m2 _ 0 _ 0 h0, RealField.ofInt_add]
  rw [foldl_cgr _ (fun k _ => by rw [gd_ne_m2 _ 0 (k + 1) _ 0 (by omega)]), foldl_add_init]

private theorem laer_v {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int}
    {v : Nat} {d : Int} (hv1 : 1 ≤ v) (hvLt : v < acc.length) :
    linAccEvalReal varVal (acc.set v (acc.getD v 0 + d)) =
      linAccEvalReal varVal acc + RealField.ofInt d * varVal v := by
  unfold linAccEvalReal; rw [List.length_set, gd_ne_m2 _ v 0 _ 0 (by omega)]
  let g : Nat → R := fun k => RealField.ofInt (acc.getD (k + 1) 0) * varVal (k + 1)
  rw [foldl_cgr (g := fun k => if k = v - 1 then g k + RealField.ofInt d * varVal v else g k)
    _ (fun m _ => by
      by_cases hmv : m = v - 1 <;> simp only [hmv, ↓reduceIte] <;> dsimp only [g]
      · rw [show v - 1 + 1 = v by omega, gd_eq_m2 _ v _ 0 hvLt, RealField.ofInt_add,
          Lean.Grind.Semiring.right_distrib]
      · rw [gd_ne_m2 _ v (m + 1) _ 0 (by omega)]),
    foldl_add_at g (acc.length - 1) (v - 1) _ (RealField.ofInt d * varVal v) (by omega)]

private theorem laer_zero {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int}
    (h0 : 0 < acc.length) (hz : ∀ i < acc.length, acc.getD i 0 = 0) :
    linAccEvalReal varVal acc = 0 := by
  unfold linAccEvalReal
  rw [hz 0 h0, RealField.ofInt_zero]
  exact foldl_zero_all fun k hk => by
    rw [hz (k + 1) (by omega), RealField.ofInt_zero, Lean.Grind.Semiring.zero_mul]

private theorem ofI_sum {R : Type} [RealField R] (g : Nat → Int) :
    ∀ n : Nat, RealField.ofInt (((List.range n).map g).sum) =
      (List.range n).foldl (fun s j => s + RealField.ofInt (g j)) (0 : R)
  | 0 => RealField.ofInt_zero
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      List.foldl_cons, List.foldl_nil, RealField.ofInt_add, ofI_sum g n]

private theorem ofI_laei {R : Type} [RealField R] (varVal : Nat → Int) (acc : List Int) :
    RealField.ofInt (R := R) (linAccEvalInt varVal acc) =
      linAccEvalReal (fun v => RealField.ofInt (varVal v)) acc := by
  unfold linAccEvalInt linAccEvalReal
  rw [RealField.ofInt_add, Lean.Grind.AddCommMonoid.add_comm (RealField.ofInt (acc.getD 0 0)),
    ofI_sum, foldl_cgr
    (g := fun j => RealField.ofInt (acc.getD (j + 1) 0) * RealField.ofInt (varVal (j + 1))) _
    (fun _ _ => RealField.ofInt_mul _ _),
    ← foldl_add_init (fun j =>
      RealField.ofInt (acc.getD (j + 1) 0) * RealField.ofInt (varVal (j + 1))),
    Lean.Grind.AddCommMonoid.zero_add]

private theorem laei_z (varVal : Nat → Int) {acc : List Int} {d : Int} (h0 : 0 < acc.length) :
    linAccEvalInt varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalInt varVal acc + d :=
  (RealField.ofInt_inj (R := Rat)).mp
    (by rw [ofI_laei, laer_z _ h0, RealField.ofInt_add, ofI_laei])

private theorem laei_v (varVal : Nat → Int) {acc : List Int} {v : Nat} {d : Int}
    (hv1 : 1 ≤ v) (hvLt : v < acc.length) :
    linAccEvalInt varVal (acc.set v (acc.getD v 0 + d)) =
      linAccEvalInt varVal acc + d * varVal v :=
  (RealField.ofInt_inj (R := Rat)).mp
    (by rw [ofI_laei, laer_v _ hv1 hvLt, RealField.ofInt_add, RealField.ofInt_mul, ofI_laei])

private theorem laei_zero (varVal : Nat → Int) {acc : List Int}
    (h0 : 0 < acc.length) (hz : ∀ i < acc.length, acc.getD i 0 = 0) :
    linAccEvalInt varVal acc = 0 :=
  (RealField.ofInt_inj (R := Rat)).mp
    (by rw [ofI_laei, laer_zero _ h0 hz, RealField.ofInt_zero])

private theorem denoteTerms_append_single {α : Type} [Lean.Grind.IntModule α]
    (ctx : Lean.Grind.Linarith.Context α) (ts : List Linarith.LinTerm) (t : Linarith.LinTerm) :
    Linarith.denoteTerms ctx (ts ++ [t]) =
      Linarith.denoteTerms ctx ts + t.coeff • ctx.get t.var := by
  induction ts with
  | nil =>
    simp [Linarith.denoteTerms, Lean.Grind.AddCommMonoid.add_zero,
      Lean.Grind.AddCommMonoid.zero_add]
  | cons _ _ ih =>
    simp only [List.cons_append, Linarith.denoteTerms, ih, Lean.Grind.AddCommMonoid.add_assoc]

private theorem laer_sub_term {R : Type} [RealField R]
    (varVal : Nat → R) (ctx : Lean.Grind.Linarith.Context R)
    {accWs : List (BitVec 64)} {nVars tv : Nat} {tc : BitVec 64}
    (h0 : ctx.get 0 = 1) (hctxV : ∀ k < nVars - 1, ctx.get (k + 1) = varVal (k + 1))
    (htv : tv < nVars) (hlen : accWs.length = nVars)
    (hsub : (accWs.getD tv 0#64 - tc).toInt = (accWs.getD tv 0#64).toInt - tc.toInt) :
    linAccEvalReal varVal ((accWs.set tv (accWs.getD tv 0#64 - tc)).map BitVec.toInt) +
      tc.toInt • ctx.get tv =
      linAccEvalReal varVal (accWs.map BitVec.toInt) := by
  have hmap : (accWs.set tv (accWs.getD tv 0#64 - tc)).map BitVec.toInt =
      (accWs.map BitVec.toInt).set tv ((accWs.map BitVec.toInt).getD tv 0 + (-tc.toInt)) := by
    rw [map_set, hsub, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
      gd_map BitVec.toInt accWs tv 0#64]; rfl
  rw [hmap]
  by_cases htv0 : tv = 0
  · subst htv0
    rw [laer_z varVal (by simp [hlen]; omega), h0, Lean.Grind.Ring.zsmul_eq_intCast_mul,
      Lean.Grind.Semiring.mul_one, show @Int.cast R Lean.Grind.Ring.intCast tc.toInt =
        RealField.ofInt tc.toInt from rfl,
      Lean.Grind.AddCommMonoid.add_assoc, RealField.ofInt_neg,
      Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_zero]
  · have hctxTv : ctx.get tv = varVal tv := by
      have h1 := hctxV (tv - 1) (by omega)
      rwa [show tv - 1 + 1 = tv by omega] at h1
    rw [laer_v varVal (by omega) (by simp [hlen]; exact htv), hctxTv,
      Lean.Grind.Ring.zsmul_eq_intCast_mul,
      show @Int.cast R Lean.Grind.Ring.intCast tc.toInt = RealField.ofInt tc.toInt from rfl,
      Lean.Grind.AddCommMonoid.add_assoc, RealField.ofInt_neg, Lean.Grind.Ring.neg_mul,
      Lean.Grind.AddCommGroup.neg_add_cancel, Lean.Grind.AddCommMonoid.add_zero]

private theorem laei_sub_term
    (varVal : Nat → Int) (ctx : Lean.Grind.Linarith.Context Int)
    {accWs : List (BitVec 64)} {nVars tv : Nat} {tc : BitVec 64}
    (h0 : ctx.get 0 = 1) (hctxV : ∀ k < nVars - 1, ctx.get (k + 1) = varVal (k + 1))
    (htv : tv < nVars) (hlen : accWs.length = nVars)
    (hsub : (accWs.getD tv 0#64 - tc).toInt = (accWs.getD tv 0#64).toInt - tc.toInt) :
    linAccEvalInt varVal ((accWs.set tv (accWs.getD tv 0#64 - tc)).map BitVec.toInt) +
      tc.toInt • ctx.get tv =
      linAccEvalInt varVal (accWs.map BitVec.toInt) := by
  have hmap : (accWs.set tv (accWs.getD tv 0#64 - tc)).map BitVec.toInt =
      (accWs.map BitVec.toInt).set tv ((accWs.map BitVec.toInt).getD tv 0 + (-tc.toInt)) := by
    rw [map_set, hsub, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl,
      gd_map BitVec.toInt accWs tv 0#64]; rfl
  rw [hmap]
  by_cases htv0 : tv = 0
  · subst htv0
    rw [laei_z varVal (by simp [hlen]; omega), h0]
    change _ + (-tc.toInt) + tc.toInt * 1 = _; omega
  · have hctxTv : ctx.get tv = varVal tv := by
      have h1 := hctxV (tv - 1) (by omega); rwa [show tv - 1 + 1 = tv by omega] at h1
    rw [laei_v varVal (by omega) (by simp [hlen]; exact htv), hctxTv]
    change _ + (-tc.toInt) * varVal tv + tc.toInt * varVal tv = _
    have : (-tc.toInt) * varVal tv + tc.toInt * varVal tv = 0 := by
      rw [← Int.add_mul, Int.add_left_neg, Int.zero_mul]
    omega

private theorem lfk_atom_holds_of_acc_zero_int {ctx : Lean.Grind.Linarith.Context Int}
    {ts : List Linarith.LinTerm} {hkind : Linarith.HypKind} {a b : Int} {rel tight : Nat}
    (hrel : (rel = 0 ∧ a ≤ b) ∨ (rel = 1 ∧ a < b) ∨ (rel = 2 ∧ a = b))
    (htight :
      (hkind = .le ∧ ((rel = 1 ∧ tight = 1) ∨ ((rel = 0 ∨ rel = 1 ∨ rel = 2) ∧ tight = 0))) ∨
      (hkind = .lt ∧ rel = 1 ∧ tight = 0) ∨
      (hkind = .eq ∧ rel = 2 ∧ tight = 0))
    (hden : Linarith.denoteTerms ctx ts = (if tight = 1 then (1 : Int) else 0) + a - b) :
    Linarith.LinHyp.holds ctx ⟨hkind, ts⟩ := by
  unfold Linarith.LinHyp.holds
  rcases htight with ⟨rfl, ⟨rfl, rfl⟩ | ⟨h012, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]; simp; omega
  · rcases h012 with rfl | rfl | rfl <;> (
      rcases hrel with ⟨h, hle⟩ | ⟨h, hlt⟩ | ⟨h, heq⟩ <;> try omega
      all_goals (rw [hden]; simp; omega))
  · rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]; simp; omega
  · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ <;> try omega
    rw [hden]; simp; omega

private theorem lfk_atom_holds_of_acc_zero_real {R : Type} [RealField R]
    {ctx : Lean.Grind.Linarith.Context R}
    {ts : List Linarith.LinTerm} {hkind : Linarith.HypKind} {a b : R} {rel : Nat}
    (hrel : (rel = 0 ∧ a ≤ b) ∨ (rel = 1 ∧ a < b) ∨ (rel = 2 ∧ a = b))
    (hmatch :
      (hkind = .le ∧ (rel = 0 ∨ rel = 1 ∨ rel = 2)) ∨
      (hkind = .lt ∧ rel = 1) ∨
      (hkind = .eq ∧ rel = 2))
    (hden : Linarith.denoteTerms ctx ts = a - b) :
    Linarith.LinHyp.holds ctx ⟨hkind, ts⟩ := by
  unfold Linarith.LinHyp.holds
  rcases hmatch with ⟨rfl, hr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hle : a ≤ b := by
      rcases hr with rfl | rfl | rfl <;> rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        first | exact h | exact Std.le_of_lt h |
          (rw [h]; exact Std.IsPreorder.le_refl _) | omega
    rw [hden]
    have h := Lean.Grind.OrderedAdd.add_le_left hle (-b)
    rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h
  · rcases hrel with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩ <;> try omega
    rw [hden]
    have h := Lean.Grind.OrderedAdd.add_lt_left hlt (-b)
    rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h
  · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩ <;> try omega
    rw [hden, heq, Lean.Grind.AddCommGroup.sub_self]

private theorem lfk_atom_holds_of_acc_zero_real_tight {R : Type} [RealField R]
    {ctx : Lean.Grind.Linarith.Context R} {ts : List Linarith.LinTerm}
    {ai bi : Int} (hlt : ai < bi)
    (hden : Linarith.denoteTerms ctx ts =
      RealField.ofInt 1 + RealField.ofInt ai - RealField.ofInt bi) :
    Linarith.LinHyp.holds ctx ⟨.le, ts⟩ := by
  unfold Linarith.LinHyp.holds; rw [hden]
  have hleZ : (1 + ai : Int) ≤ bi := by omega
  have hleR : RealField.ofInt (R := R) (1 + ai) ≤ RealField.ofInt bi :=
    RealField.ofInt_le_iff.mpr hleZ
  rw [RealField.ofInt_add] at hleR
  have h := Lean.Grind.OrderedAdd.add_le_left hleR (-RealField.ofInt bi)
  rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h

public theorem decodeOneLfkHyp_unpack {hypBs : List UInt8} {h : Linarith.LinHyp}
    (hh : decodeOneLfkHyp? hypBs = some h) :
    let hhdr := (auxRd64 hypBs 0).toNat
    let nt := hhdr / 256
    8 ≤ hypBs.length ∧
    8 * (1 + 2 * nt) ≤ hypBs.length ∧
    Linarith.decodeKind (hhdr % 256) = some h.kind ∧
    h.terms.length = nt ∧
    h.terms = (List.range nt).map fun j =>
      { var := (auxRd64 hypBs (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 hypBs (8 * (2 + 2 * j))).toInt } := by
  dsimp only; unfold decodeOneLfkHyp? at hh
  by_cases h8 : hypBs.length < 8
  · simp [h8] at hh
  · simp only [h8, ↓reduceIte] at hh
    cases hk : Linarith.decodeKind ((auxRd64 hypBs 0).toNat % 256) with
    | none => simp [hk] at hh
    | some kd =>
      simp only [hk] at hh
      by_cases hlen : 8 * (1 + 2 * ((auxRd64 hypBs 0).toNat / 256)) ≤ hypBs.length
      · simp only [hlen, ↓reduceIte, Option.some.injEq] at hh; subst hh
        exact ⟨by omega, hlen, rfl, by simp, rfl⟩
      · simp [hlen] at hh

public theorem wp_tern_i32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Val i32} {vT vF : Nat} {heq : _} {body : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (body (if x = 1#32 then BitVec.ofNat 32 vT else BitVec.ofNat 32 vF, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons body .nil) fun ⟨J, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .eq i32 .bool heq) (Arg.var x, Arg.imm 1, ())) fun ⟨c, ⟨⟩⟩ =>
        .jnz (Arg.var c) (.jump J (Arg.imm vT, ())) (.jump J (Arg.imm vF, ()))) m := by
  refine wp_join_grp_mem
    (fun (v, ()) => v = if x = 1#32 then BitVec.ofNat 32 vT else BitVec.ofNat 32 vF)
    (fun ⟨_, ⟨⟩⟩ hv => hv ▸ h) fun _ hJ => ?_
  c0_hstraight; refine wp_jnz_split' (fun hT => ?_) (fun hF => ?_)
  · have h1 : x = 1#32 := of_decide_eq_true hT; c0_hstraight; exact hJ _ (by simp [h1])
  · have h1 : x ≠ 1#32 := of_decide_eq_false hF; c0_hstraight; exact hJ _ (by simp [h1])

private theorem region_carve_acc {p : BitVec 64} {nVars scrLen : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hscr : 8 * nVars + 64 ≤ scrLen) (hfit : p.toNat + scrLen < 2 ^ 64)
    (hm : (region p scrLen ⋆ R) m) :
    ∃ accWs : List (BitVec 64), accWs.length = nVars ∧
      (array (t := i64) p accWs ⋆
        region (p + BitVec.ofNat 64 (8 * nVars)) (scrLen - 8 * nVars) ⋆ R) m := by
  obtain ⟨accWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := nVars) (by omega) (by omega) hm
  exact ⟨accWs, hlen, sep_cast hm1 (by rw [array64_eq_array]; ac_rfl)⟩

private theorem acc_to_region {p : BitVec 64} {nVars scrLen : Nat} {accWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hscr : 8 * nVars + 64 ≤ scrLen)
    (hfit : p.toNat + scrLen < 2 ^ 64) (haccLen : accWs.length = nVars)
    (hm : (array (t := i64) p accWs ⋆
      region (p + BitVec.ofNat 64 (8 * nVars)) (scrLen - 8 * nVars) ⋆ R) m) :
    (region p scrLen ⋆ R) m := by
  have hmA : (array64 p accWs ⋆
      (region (p + BitVec.ofNat 64 (8 * nVars)) (scrLen - 8 * nVars) ⋆ R)) m := by
    rw [array64_eq_array]; exact sep_cast hm (by rw [sep_assoc])
  have hreg : (region p (8 * nVars) ⋆
      (region (p + BitVec.ofNat 64 (8 * nVars)) (scrLen - 8 * nVars) ⋆ R)) m :=
    sep_mono (P := array64 p accWs) (P' := region p (8 * nVars))
      (fun _ h => array64_to_region_len haccLen (by omega) h) hmA
  have h2 : ((region p (8 * nVars) ⋆
      region (p + BitVec.ofNat 64 (8 * nVars)) (scrLen - 8 * nVars)) ⋆ R) m :=
    sep_cast hreg (by rw [sep_assoc])
  rwa [region_merge_of_sum (n := scrLen) rfl (by omega) (by omega)] at h2

private theorem order_rel_of_cmp {α : Type} [LT α] [LE α]
    (not_le_iff : ∀ {x y : α}, ¬ x ≤ y ↔ y < x)
    (not_lt_iff : ∀ {x y : α}, ¬ x < y ↔ y ≤ x)
    {nr : NodeRec} {opLe opLt opGe opGt : UInt16}
    (hne12 : opLe ≠ opLt) (hne13 : opLe ≠ opGe) (hne14 : opLe ≠ opGt)
    (hne23 : opLt ≠ opGe) (hne24 : opLt ≠ opGt) (hne34 : opGe ≠ opGt)
    (hneEq1 : NodeOp.eq.toUInt16 ≠ opLe) (hneEq2 : NodeOp.eq.toUInt16 ≠ opLt)
    (hneEq3 : NodeOp.eq.toUInt16 ≠ opGe) (hneEq4 : NodeOp.eq.toUInt16 ≠ opGt)
    {effNeg : Bool} {rel : Nat} {aTid bTid : UInt32} {val : Nat → α}
    (hbranch :
      (nr.op = opLe ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = opLt ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = opGe ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = opGt ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ rel = 2 ∧ aTid = nr.a0 ∧ bTid = nr.a1))
    (hAtom :
      let x := val nr.a0.toNat
      let y := val nr.a1.toNat
      let atomHolds : Prop :=
        if nr.op = opLe then x ≤ y
        else if nr.op = opLt then x < y
        else if nr.op = opGe then y ≤ x
        else if nr.op = opGt then y < x
        else nr.op = NodeOp.eq.toUInt16 ∧ x = y
      if effNeg then ¬ atomHolds else atomHolds) :
    (rel = 0 ∧ val aTid.toNat ≤ val bTid.toNat) ∨
    (rel = 1 ∧ val aTid.toNat < val bTid.toNat) ∨
    (rel = 2 ∧ val aTid.toNat = val bTid.toNat) := by
  dsimp only at hAtom
  rcases hbranch with
    ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
    ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
    ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
    ⟨hop, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
    ⟨hop, rfl, rfl, rfl, rfl⟩
  · simp only [hop, ↓reduceIte, Bool.false_eq_true] at hAtom; exact Or.inl ⟨rfl, hAtom⟩
  · simp only [hop, ↓reduceIte] at hAtom; exact Or.inr (Or.inl ⟨rfl, not_le_iff.mp hAtom⟩)
  · simp only [hop, Ne.symm hne12, ↓reduceIte, Bool.false_eq_true] at hAtom
    exact Or.inr (Or.inl ⟨rfl, hAtom⟩)
  · simp only [hop, Ne.symm hne12, ↓reduceIte] at hAtom; exact Or.inl ⟨rfl, not_lt_iff.mp hAtom⟩
  · simp only [hop, Ne.symm hne13, Ne.symm hne23, ↓reduceIte, Bool.false_eq_true] at hAtom
    exact Or.inl ⟨rfl, hAtom⟩
  · simp only [hop, Ne.symm hne13, Ne.symm hne23, ↓reduceIte] at hAtom
    exact Or.inr (Or.inl ⟨rfl, not_le_iff.mp hAtom⟩)
  · simp only [hop, Ne.symm hne14, Ne.symm hne24, Ne.symm hne34, ↓reduceIte,
      Bool.false_eq_true] at hAtom
    exact Or.inr (Or.inl ⟨rfl, hAtom⟩)
  · simp only [hop, Ne.symm hne14, Ne.symm hne24, Ne.symm hne34, ↓reduceIte] at hAtom
    exact Or.inl ⟨rfl, not_lt_iff.mp hAtom⟩
  · simp only [hop, hneEq1, hneEq2, hneEq3, hneEq4, ↓reduceIte, Bool.false_eq_true] at hAtom
    exact Or.inr (Or.inr ⟨rfl, hAtom.2⟩)

@[expose] public def MatchFastF (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (accWs : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  match fMode with
  | none => F
  | some (fscr, htCap, htWs) =>
    fun m => ∃ (nd ovf : Nat) (dirty : List (BitVec 32)),
      nd ≤ 256 ∧ ovf ≤ 1 ∧ dirty.length = 256 ∧ LfkDirtyCovers accWs dirty nd ovf ∧
      (array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆
       array (t := i32) (fscr + 1056#64) htWs ⋆ F) m

public theorem sep_mfast_elim {fscr : BitVec 64} {htCap : Nat} {htWs : List (BitVec 32)}
    {accWs : List (BitVec 64)} {F R : Mem 64 → Prop} {m : Mem 64}
    (h : (MatchFastF (some (fscr, htCap, htWs)) accWs F ⋆ R) m) :
    ∃ (nd ovf : Nat) (dirty : List (BitVec 32)),
      nd ≤ 256 ∧ ovf ≤ 1 ∧ dirty.length = 256 ∧ LfkDirtyCovers accWs dirty nd ovf ∧
      (array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆
       array (t := i32) (fscr + 1056#64) htWs ⋆ F ⋆ R) m := by
  obtain ⟨m1, m2, hdisj, hunion, ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩, hm2⟩ :=
    (sep_iff ..).mp h
  refine ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, ?_⟩
  have h1 : ((array (t := i64) fscr
      [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
       BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
      array (t := i32) (fscr + 32#64) dirty ⋆
      array (t := i32) (fscr + 1056#64) htWs ⋆ F) ⋆ R) m :=
    (sep_iff ..).mpr ⟨m1, m2, hdisj, hunion, hm1, hm2⟩
  exact sep_cast h1 (by ac_rfl)

public theorem sep_mfast_intro {fscr : BitVec 64} {htCap nd ovf : Nat}
    {dirty htWs : List (BitVec 32)} {accWs : List (BitVec 64)} {F R : Mem 64 → Prop} {m : Mem 64}
    (hnd : nd ≤ 256) (hovf : ovf ≤ 1) (hdL : dirty.length = 256)
    (hcov : LfkDirtyCovers accWs dirty nd ovf)
    (h : (array (t := i64) fscr
      [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
       BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
      array (t := i32) (fscr + 32#64) dirty ⋆
      array (t := i32) (fscr + 1056#64) htWs ⋆ F ⋆ R) m) :
    (MatchFastF (some (fscr, htCap, htWs)) accWs F ⋆ R) m := by
  have h1 : ((array (t := i64) fscr
      [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
       BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
      array (t := i32) (fscr + 32#64) dirty ⋆
      array (t := i32) (fscr + 1056#64) htWs ⋆ F) ⋆ R) m := sep_cast h (by ac_rfl)
  exact sep_mono (fun _ hm1 => ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩) h1

public theorem mfast_set0 {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {accWs : List (BitVec 64)} {v : BitVec 64} {F R : Mem 64 → Prop} {m : Mem 64}
    (h : (MatchFastF fMode accWs F ⋆ R) m) :
    (MatchFastF fMode (accWs.set 0 v) F ⋆ R) m := by
  cases fMode with
  | none => exact h
  | some p =>
    rcases p with ⟨fscr, htCap, htWs⟩
    rcases sep_mfast_elim h with ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩
    exact sep_mfast_intro hnd hovf hdL (lfkDirtyCovers_set0 hcov) hm1

public theorem mfast_div {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {accWs accWs' : List (BitVec 64)} {g : Nat} {F R : Mem 64 → Prop} {m : Mem 64}
    (hlen : accWs'.length = accWs.length) (hg : 1 ≤ g)
    (hmul : ∀ i < accWs.length, (accWs.getD i 0#64).toInt = (g : Int) * (accWs'.getD i 0#64).toInt)
    (h : (MatchFastF fMode accWs F ⋆ R) m) :
    (MatchFastF fMode accWs' F ⋆ R) m := by
  cases fMode with
  | none => exact h
  | some p =>
    rcases p with ⟨fscr, htCap, htWs⟩
    rcases sep_mfast_elim h with ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩
    exact sep_mfast_intro hnd hovf hdL (lfkDirtyCovers_div_all hlen hg hmul hcov) hm1

public abbrev MatchAtomAccMem (p0 pC pW accB : BitVec 64) (in0 cert : List UInt8)
    (st : CpcState) (nVars remB : Nat) (accWs : List (BitVec 64))
    (R_hyp : Mem 64 → Prop) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆
    array (t := i64) accB accWs ⋆
    region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆
    MatchFastF fMode accWs F

public abbrev MatchAccEvalEq (d : DagView) (vmapTids : List UInt32) (arithSort tight : Nat)
    (scale g : Int) (aTid bTid : UInt32) (accWs : List (BitVec 64))
    (ts : List Linarith.LinTerm) : Prop :=
  if arithSort = 0 then
    ∀ (ival : Nat → Int) (ctx : Lean.Grind.Linarith.Context Int),
      IsIntHom d ival → ctx.get 0 = 1 →
      (∀ k < vmapTids.length, ctx.get (k + 1) = ival (vmapTids.getD k 0).toNat) →
      linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (accWs.map BitVec.toInt) +
        Linarith.denoteTerms ctx ts =
        (if tight = 1 then (1 : Int) else 0) + ival aTid.toNat - ival bTid.toNat
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R)
      (ctx : Lean.Grind.Linarith.Context R),
      IsRealHom d ival rval →
      let nval (tid : Nat) : R :=
        if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
      ctx.get 0 = 1 →
      (∀ k < vmapTids.length, ctx.get (k + 1) = nval (vmapTids.getD k 0).toNat) →
      RealField.ofInt g *
        (linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (accWs.map BitVec.toInt) +
          Linarith.denoteTerms ctx ts) =
        RealField.ofInt (if tight = 1 then 1 else 0) +
          RealField.ofInt scale * (nval aTid.toNat - nval bTid.toNat)

public theorem wp_store_acc64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

public theorem wp_load_acc64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (.load i64 a k) m := by
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd] at hk
  exact FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i64) (by decide) hi hm) hk

public theorem wp_load_u32_m2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hk : wp Γ Q X (k (xs.getD i 0#32)) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hgd : xs.getD i 0#32 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hgd] at hk
  exact FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

public theorem wp_store_u32_m2 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

public theorem bv64_pack_nv_as_fm {nv asBv fmBv : BitVec 64}
    (hnv : nv.toNat < 2 ^ 32) (has : asBv.toNat ≤ 1) (hfm : fmBv.toNat ≤ 1) :
    let p := (nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))
    (p &&& 0xFFFFFFFF#64).toNat = nv.toNat ∧
    ((p >>> 32) &&& 1#64).toNat = asBv.toNat ∧
    ((p >>> 33) &&& 1#64) = fmBv := by
  have hbit : ∀ {x : BitVec 64} {k i : Nat}, x.toNat < 2 ^ k → k ≤ i → x.getLsbD i = false :=
    fun hx hki => Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hki))
  have h1 : (((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) &&&
      0xFFFFFFFF#64) = nv := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · have hm : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
        show (2 ^ 32 - 1 : Nat).testBit i = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h32
      have h33 : i < 33 := by omega
      simp [hm, h32, h33]
    · have hm : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = false :=
        hbit (k := 32) (by decide) (by omega)
      rw [hm, Bool.and_false, hbit (k := 32) hnv (by omega)]
  have h2 : ((((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) >>> 32) &&&
      1#64) = asBv := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0
      have hnv32 : nv[32] = false := by
        rw [← BitVec.getLsbD_eq_getElem]; exact hbit (x := nv) (i := 32) (k := 32) hnv (by decide)
      simp [hnv32]
    · have hm : (1#64 : BitVec 64).getLsbD i = false := hbit (k := 1) (by decide) (by omega)
      rw [hm, Bool.and_false, hbit (x := asBv) (k := 1) (by omega) (by omega)]
  have h3 : ((((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) >>> 33) &&&
      1#64) = fmBv := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0
      have hnv33 : nv[33] = false := by
        rw [← BitVec.getLsbD_eq_getElem]; exact hbit (x := nv) (i := 33) (k := 32) hnv (by decide)
      have has1 : asBv[1] = false := by
        rw [← BitVec.getLsbD_eq_getElem]
        exact hbit (x := asBv) (i := 1) (k := 1) (by omega) (by decide)
      simp [hnv33, has1]
    · have hm : (1#64 : BitVec 64).getLsbD i = false := hbit (k := 1) (by decide) (by omega)
      rw [hm, Bool.and_false, hbit (x := fmBv) (k := 1) (by omega) (by omega)]
  exact ⟨congrArg BitVec.toNat h1, congrArg BitVec.toNat h2, h3⟩

public theorem bv64_pack32_lo_hi {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat ≤ 1) :
    ((a ||| (b <<< (32 : Nat))) &&& 0xFFFFFFFF#64).toNat = a.toNat ∧
    ((a ||| (b <<< (32 : Nat))) >>> 32).toNat = b.toNat := by
  have hand : (a &&& (b <<< (32 : Nat))) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h32 : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [h32]
    · have hb0 : a.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h32)))
      rw [hb0, Bool.false_and]
  have hadd : (a ||| (b <<< (32 : Nat))).toNat = a.toNat + b.toNat * 2 ^ 32 := by
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_and, hadd, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_ushiftRight, hadd, Nat.shiftRight_eq_div_pow]; omega

public abbrev LfkAccBnd (accWs : List (BitVec 64)) (nVars : Nat) : Prop :=
  ∀ i < nVars, -0x10000000000000 < (accWs.getD i 0#64).toInt ∧
    (accWs.getD i 0#64).toInt < 0x10000000000000

public theorem bv64_mul8_idx {v : BitVec 64} (hv : 8 * v.toNat < 2 ^ 64) :
    v * (8 : Val i64) = BitVec.ofNat 64 (8 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (v * 8#64).toNat = (BitVec.ofNat 64 (8 * v.toNat)).toNat
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]; omega

public theorem wp_call_lin_accum {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAcc : Γ.Has "cpc_lin_accum_expr" cpcLinAccumExprSpec)
    {wfMode : WfMode} {p0 in0Len pC certLen workLen pW vmapPtr nvS fscr accB : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {st : CpcState} {vmapOff nVars arithSort remB : Nat}
    {accWs : List (BitVec 64)} {R_hyp : Mem 64 → Prop}
    {fMode : Option (BitVec 64 × Nat × List (BitVec 32))} {F : Mem 64 → Prop}
    {aWork : Arg Val i64} {aRoot : Arg Val i32} {aScale aVmap aNvS aScr : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hwFit : pW.toNat + workLen.toNat < 2 ^ 64)
    (hstEq : st = mkExpectedCpcState p0 in0Len pC certLen pW workLen p c st.cur_depth)
    (haW : aWork.val = pW) (haVm : aVmap.val = vmapPtr)
    (haNv : aNvS.val = nvS) (haS : aScr.val = fscr)
    (hnvLo : (nvS &&& 0xFFFFFFFF#64).toNat = nVars)
    (hnvHi : ((nvS >>> 32) &&& 1#64).toNat = arithSort)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 0x04000001) (hasLe : arithSort ≤ 1)
    (hrootLt : aRoot.val.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hrootSort : if arithSort = 0 then (⟨p, c⟩ : DagView).nodeSortExt aRoot.val.toNat = .int
      else (⟨p, c⟩ : DagView).nodeSortExt aRoot.val.toNat = .int ∨
        (⟨p, c⟩ : DagView).nodeSortExt aRoot.val.toNat = .real)
    (hvmPtr : vmapPtr = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (hvmBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length)
    (haL : accWs.length = nVars) (haccB : LfkAccBnd accWs nVars)
    (hfm0 : ((nvS >>> 33) &&& 1#64) = 0#64 → fMode = none ∧ accB = fscr ∧
      fscr.toNat ≥ pW.toNat ∧ fscr.toNat + 8 * nVars + remB = pW.toNat + workLen.toNat)
    (hfm1 : ((nvS >>> 33) &&& 1#64) ≠ 0#64 → ∃ htCap htWs, fMode = some (fscr, htCap, htWs) ∧
      16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧
      accB = fscr + BitVec.ofNat 64 (1056 + 4 * htCap) ∧
      fscr.toNat ≥ pW.toNat ∧
      fscr.toNat + (1056 + 4 * htCap + 8 * nVars) + remB = pW.toNat + workLen.toNat)
    (hm : MatchAtomAccMem p0 pC pW accB in0 cert st nVars remB accWs R_hyp fMode F m)
    (hk : ∀ (r : BitVec 64) (accWs' : List (BitVec 64)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → accWs'.length = nVars →
      MatchAtomAccMem p0 pC pW accB in0 cert st nVars remB accWs' R_hyp fMode F m' →
      (r = 1#64 → LfkAccBnd accWs' nVars ∧
        let d : DagView := ⟨p, c⟩
        let vmapTids := auxVmapTids (cert.drop (c.header.layout.auxOff + vmapOff)) 1 (nVars - 1)
        if arithSort = 0 then
          ∀ ival, IsIntHom d ival →
            linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
              (accWs'.map BitVec.toInt) =
              linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                (accWs.map BitVec.toInt) + aScale.val.toInt * ival aRoot.val.toNat
        else
          ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
            IsRealHom d ival rval →
            let nval (tid : Nat) : R :=
              if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
            linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
              (accWs'.map BitVec.toInt) =
              linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                (accWs.map BitVec.toInt) +
                RealField.ofInt aScale.val.toInt * nval aRoot.val.toNat) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) "cpc_lin_accum_expr"
      (aWork, aRoot, aScale, aVmap, aNvS, aScr, ()) k) m := by
  have haccMem : ∀ w ∈ accWs, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000 := by
    intro w hw; rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    have hgd : accWs.getD i 0#64 = accWs[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [← hgd]; exact haccB i (by omega)
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haVm, haNv, haS]; apply hAcc
  unfold cpcLinAccumExprSpec
  by_cases hfm : ((nvS >>> 33) &&& 1#64) = 0#64
  · simp only [hfm, ↓reduceIte]
    rcases hfm0 hfm with ⟨rfl, haccEq, hge, hend⟩; subst accB
    have hmIn : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
        array (t := i64) fscr accWs ⋆
        region (fscr + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)) remB ⋆
        (R_hyp ⋆ F)) m := by
      rw [hnvLo]; dsimp (config := { zeta := false }) only [MatchAtomAccMem, MatchFastF] at hm
      exact sep_cast hm (by ac_rfl)
    refine ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c,
      aSr, aSy, aNd, st, vmapOff, accWs, remB, R_hyp ⋆ F,
      hctx, hwFit, hstEq, by rw [hnvLo]; exact hnvPos, by rw [hnvLo]; exact hnvLe,
      by rw [hnvHi]; exact hasLe, hrootLt, by rw [hnvHi]; exact hrootSort, hvmPtr,
      by rw [hnvLo]; exact hvmBnd, by rw [hnvLo]; exact haL, haccMem, hge,
      by rw [hnvLo]; exact hend, hmIn, fun r accWs' m' hr01 haL' hm' hrOk => ?_⟩
    rw [hnvLo] at haL' hm' hrOk; rw [hnvHi] at hrOk
    have hmOut : MatchAtomAccMem p0 pC pW fscr in0 cert st nVars remB accWs' R_hyp none F m' := by
      dsimp only [MatchAtomAccMem, MatchFastF]; exact sep_cast hm' (by ac_rfl)
    refine hk r accWs' m' hr01 haL' hmOut fun h1 => ?_
    rcases hrOk h1 with ⟨hb', hev'⟩
    refine ⟨fun i hi => ?_, hev'⟩
    have hlt' : i < accWs'.length := by omega
    have hgd : accWs'.getD i 0#64 = accWs'[i]'hlt' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
    rw [hgd]; exact hb' _ (List.getElem_mem hlt')
  · simp only [hfm, ↓reduceIte]
    rcases hfm1 hfm with ⟨htCap, htWs, rfl, hhtLo, hhtHi, hhtL, rfl, hge, hend⟩
    have hmF : (MatchFastF (some (fscr, htCap, htWs)) accWs F ⋆
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆
         array (t := i64) (fscr + BitVec.ofNat 64 (1056 + 4 * htCap)) accWs ⋆
         region (fscr + BitVec.ofNat 64 (1056 + 4 * htCap) + BitVec.ofNat 64 (8 * nVars)) remB)) m
      := by unfold MatchAtomAccMem at hm; exact sep_cast hm (by ac_rfl)
    rcases sep_mfast_elim hmF with ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩
    have hregP : fscr + BitVec.ofNat 64 (1056 + 4 * htCap) + BitVec.ofNat 64 (8 * nVars) =
        fscr + BitVec.ofNat 64 (1056 + 4 * htCap + 8 * nVars) := ptr_add_ofNat_assoc ..
    rw [hregP] at hm1
    have hmIn : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
        LfkFastScrAt fscr (nvS &&& 0xFFFFFFFF#64).toNat htCap nd ovf remB dirty htWs accWs ⋆
        (R_hyp ⋆ F)) m := by
      rw [hnvLo]; unfold LfkFastScrAt; dsimp only; exact sep_cast hm1 (by ac_rfl)
    refine ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c,
      aSr, aSy, aNd, st, vmapOff, htCap, nd, ovf, remB, dirty, htWs, accWs, R_hyp ⋆ F,
      hctx, hwFit, hstEq, by rw [hnvLo]; exact hnvPos, by rw [hnvLo]; exact hnvLe,
      by rw [hnvHi]; exact hasLe, hrootLt, by rw [hnvHi]; exact hrootSort, hvmPtr,
      by rw [hnvLo]; exact hvmBnd,
      ⟨hhtLo, hhtHi, hnd, hovf, hdL, hhtL, by rw [hnvLo]; exact haL, hge,
       by rw [hnvLo]; exact hend⟩, hcov, haccMem, hmIn,
      fun r nd' ovf' dirty' accWs' m' hr01 hnd' hovf' hd'L haL' hcov' hm' hrOk => ?_⟩
    rw [hnvLo] at haL' hm' hrOk; rw [hnvHi] at hrOk
    unfold LfkFastScrAt at hm'; dsimp only at hm'; rw [← hregP] at hm'
    have hmMF := sep_mfast_intro hnd' hovf' hd'L hcov' (sep_cast hm' (by ac_rfl) :
      (array (t := i64) fscr [BitVec.ofNat 64 nd', BitVec.ofNat 64 ovf',
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty' ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆ F ⋆
       (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆
        array (t := i64) (fscr + BitVec.ofNat 64 (1056 + 4 * htCap)) accWs' ⋆
        region (fscr + BitVec.ofNat 64 (1056 + 4 * htCap) + BitVec.ofNat 64 (8 * nVars)) remB)) m')
    have hmOut : MatchAtomAccMem p0 pC pW (fscr + BitVec.ofNat 64 (1056 + 4 * htCap)) in0 cert st
        nVars remB accWs' R_hyp (some (fscr, htCap, htWs)) F m' := by
      unfold MatchAtomAccMem; exact sep_cast hmMF (by ac_rfl)
    refine hk r accWs' m' hr01 haL' hmOut fun h1 => ?_
    rcases hrOk h1 with ⟨hb', hev'⟩
    refine ⟨fun i hi => ?_, hev'⟩
    have hlt' : i < accWs'.length := by omega
    have hgd : accWs'.getD i 0#64 = accWs'[i]'hlt' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
    rw [hgd]; exact hb' _ (List.getElem_mem hlt')

public theorem match_init_tight_eval {d : DagView} {vmapTids : List UInt32}
    {accZ : List (BitVec 64)} {nVars arithSort : Nat} {tightBv : BitVec 32}
    (hnvPos : 0 < nVars) (haL : accZ.length = nVars)
    (hz : ∀ i < nVars, accZ.getD i 0#64 = 0#64)
    (ht01 : tightBv = 0#32 ∨ tightBv = 1#32) :
    let acc1 := if tightBv = 1#32 then accZ.set 0 1#64 else accZ
    acc1.length = nVars ∧ LfkAccBnd acc1 nVars ∧
    (if arithSort = 0 then
      ∀ ival : Nat → Int,
        linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) =
          if tightBv.toNat = 1 then 1 else 0
    else
      ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
        let nval (tid : Nat) : R :=
          if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
        linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) =
          RealField.ofInt (if tightBv.toNat = 1 then 1 else 0)) := by
  dsimp only
  have hzInt : ∀ i < (accZ.map BitVec.toInt).length, (accZ.map BitVec.toInt).getD i 0 = 0 := by
    intro i hi; simp only [List.length_map, haL] at hi
    rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map BitVec.toInt accZ i 0#64,
      hz i hi]
  rcases ht01 with rfl | rfl
  · simp only [show (0#32 = 1#32) ↔ False by decide, ↓reduceIte,
      show (0#32 : BitVec 32).toNat = 0 from rfl, show (0 = 1) ↔ False by decide]
    refine ⟨haL, fun i hi => by rw [hz i hi]; decide, ?_⟩
    by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival; exact laei_zero _ (by simp [haL]; exact hnvPos) hzInt
    · intro R _ ival rval
      rw [laer_zero _ (by simp [haL]; exact hnvPos) hzInt, RealField.ofInt_zero]
  · simp only [↓reduceIte, show (1#32 : BitVec 32).toNat = 1 from rfl]
    have hmap1 : (accZ.set 0 1#64).map BitVec.toInt =
        (accZ.map BitVec.toInt).set 0 ((accZ.map BitVec.toInt).getD 0 0 + 1) := by
      rw [map_set, hzInt 0 (by simp [haL]; exact hnvPos)]; rfl
    refine ⟨by simp [haL], fun i hi => ?_, ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0; rw [gd_eq_m2 _ 0 _ _ (by omega)]; decide
      · rw [gd_ne_m2 _ 0 i _ _ (Ne.symm hi0), hz i hi]; decide
    · by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte]
      · intro ival
        rw [hmap1, laei_z _ (by simp [haL]; exact hnvPos),
          laei_zero _ (by simp [haL]; exact hnvPos) hzInt, Int.zero_add]
      · intro R _ ival rval
        rw [hmap1, laer_z _ (by simp [haL]; exact hnvPos),
          laer_zero _ (by simp [haL]; exact hnvPos) hzInt, Lean.Grind.AddCommMonoid.zero_add]

public theorem match_accum2_close {d : DagView} {vmapTids : List UInt32}
    {acc1 acc2 acc3 : List (BitVec 64)} {arithSort tight : Nat} {aTid bTid : UInt32}
    {scaleBv : BitVec 64} (hscale0 : arithSort = 0 → scaleBv = 1#64)
    (hnegSc : (-scaleBv).toInt = -scaleBv.toInt)
    (h1 : if arithSort = 0 then
        ∀ ival : Nat → Int,
          linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) =
            if tight = 1 then 1 else 0
      else
        ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
          let nval (tid : Nat) : R :=
            if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
          linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) =
            RealField.ofInt (if tight = 1 then 1 else 0))
    (h2 : if arithSort = 0 then
        ∀ ival, IsIntHom d ival →
          linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc2.map BitVec.toInt) =
            linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) +
              scaleBv.toInt * ival aTid.toNat
      else
        ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
          IsRealHom d ival rval →
          let nval (tid : Nat) : R :=
            if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
          linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc2.map BitVec.toInt) =
            linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc1.map BitVec.toInt) +
              RealField.ofInt scaleBv.toInt * nval aTid.toNat)
    (h3 : if arithSort = 0 then
        ∀ ival, IsIntHom d ival →
          linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc3.map BitVec.toInt) =
            linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (acc2.map BitVec.toInt) +
              (-scaleBv).toInt * ival bTid.toNat
      else
        ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
          IsRealHom d ival rval →
          let nval (tid : Nat) : R :=
            if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
          linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc3.map BitVec.toInt) =
            linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (acc2.map BitVec.toInt) +
              RealField.ofInt (-scaleBv).toInt * nval bTid.toNat) :
    MatchAccEvalEq d vmapTids arithSort tight scaleBv.toInt 1 aTid bTid acc3 [] := by
  unfold MatchAccEvalEq
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at h1 h2 h3 ⊢
  · intro ival ctx hih _ _
    have hs1 : scaleBv.toInt = 1 := by rw [hscale0 has0]; rfl
    simp only [Linarith.denoteTerms, Int.add_zero]
    rw [h3 ival hih, h2 ival hih, h1 ival, hnegSc, hs1]; omega
  · intro R _ ival rval ctx hrh _ _
    simp only [Linarith.denoteTerms, Lean.Grind.AddCommMonoid.add_zero]
    rw [RealField.ofInt_one, Lean.Grind.Semiring.one_mul, h3 R ival rval hrh, h2 R ival rval hrh,
      h1 R ival rval, hnegSc, RealField.ofInt_neg, Lean.Grind.Ring.neg_mul,
      ← Lean.Grind.Ring.mul_neg, Lean.Grind.AddCommMonoid.add_assoc,
      ← Lean.Grind.Semiring.left_distrib, ← Lean.Grind.AddCommGroup.sub_eq_add_neg]

public theorem match_div_eval {d : DagView} {vmapTids : List UInt32}
    {acc3 acc3' : List (BitVec 64)} {arithSort tight nVars : Nat} {aTid bTid : UInt32}
    {scaleBv gBv : BitVec 64} (hnvPos : 0 < nVars)
    (ha3L : acc3.length = nVars) (ha3'L : acc3'.length = nVars)
    (has0_g : arithSort = 0 → gBv = 1#64)
    (hmul : ∀ i < nVars, (acc3.getD i 0#64).toInt = (gBv.toNat : Int) * (acc3'.getD i 0#64).toInt)
    (hsum : MatchAccEvalEq d vmapTids arithSort tight scaleBv.toInt 1 aTid bTid acc3 []) :
    MatchAccEvalEq d vmapTids arithSort tight scaleBv.toInt (gBv.toNat : Int) aTid bTid acc3' []
      := by
  unfold MatchAccEvalEq at hsum ⊢
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hsum ⊢
  · have hg1 : gBv.toNat = 1 := by rw [has0_g has0]; rfl
    have heq : acc3'.map BitVec.toInt = acc3.map BitVec.toInt := by
      apply List.ext_getElem (by simp [ha3L, ha3'L])
      intro i hi1 hi2
      simp only [List.getElem_map]
      have h1 := hmul i (by simp [ha3'L] at hi1; exact hi1)
      rw [hg1] at h1
      have hgd1 : acc3.getD i 0#64 =
          acc3[i]'(by simp only [List.length_map] at hi2; exact hi2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      have hgd2 : acc3'.getD i 0#64 =
          acc3'[i]'(by simp only [List.length_map] at hi1; exact hi1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      rw [hgd1, hgd2] at h1; omega
    rw [heq]; exact hsum
  · intro R _ ival rval ctx hrh h0 hctxV
    have h1 := hsum R ival rval ctx hrh h0 hctxV
    simp only [Linarith.denoteTerms, Lean.Grind.AddCommMonoid.add_zero] at h1 ⊢
    rw [RealField.ofInt_one, Lean.Grind.Semiring.one_mul] at h1
    rw [← h1]
    symm
    refine linAccEvalReal_scale_of_mul _ (gBv.toNat : Int) (by simp [ha3L, ha3'L])
      (by simp [ha3L]; exact hnvPos) fun i hi => ?_
    simp only [List.length_map, ha3L] at hi
    rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map, gd_map]
    exact hmul i hi

public theorem match_atom_finish_holds {d : DagView} {vmapTids : List UInt32}
    {h : Linarith.LinHyp} {atomTid : UInt32} {curTid : Nat} {effNeg neg isIntAtom : Bool}
    {nr : NodeRec} {arithSort nVars rel tight : Nat} {scale g : Int} {aTid bTid : UInt32}
    {acc4 : List (BitVec 64)}
    (hsPos : 0 < scale) (hgPos : 0 < g) (hInt1 : isIntAtom = true → scale = 1 ∧ g = 1)
    (hnvPos : 0 < nVars) (hvmapLen : vmapTids.length = nVars - 1)
    (ha4L : acc4.length = nVars) (hz4 : ∀ i < nVars, acc4.getD i 0#64 = 0#64)
    (hvars : ∀ k (hk : k < h.terms.length), (h.terms[k]'hk).var < nVars)
    (hunw : (curTid = atomTid.toNat ∧ effNeg = neg) ∨
      (∃ inner, subUnwrapNot? d atomTid.toNat = some inner ∧ inner ≠ noneId ∧
        curTid = inner.toNat ∧ effNeg = !neg))
    (hcurLt : curTid < d.nNodes) (hnr : d.nodeRec? curTid = some nr) (har2 : nr.ar = .inline2)
    (ha0S : d.nodeSortExt nr.a0.toNat = if isIntAtom then .int else .real)
    (ha1S : d.nodeSortExt nr.a1.toNat = if isIntAtom then .int else .real)
    (has0_int : arithSort = 0 → isIntAtom = true)
    (haEq : aTid = nr.a0 ∨ aTid = nr.a1) (hbEq : bTid = nr.a0 ∨ bTid = nr.a1)
    (hcmp :
      let opLe := if isIntAtom then NodeOp.intLe.toUInt16 else NodeOp.realLe.toUInt16
      let opLt := if isIntAtom then NodeOp.intLt.toUInt16 else NodeOp.realLt.toUInt16
      let opGe := if isIntAtom then NodeOp.intGe.toUInt16 else NodeOp.realGe.toUInt16
      let opGt := if isIntAtom then NodeOp.intGt.toUInt16 else NodeOp.realGt.toUInt16
      (nr.op = opLe ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = opLt ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0))) ∨
      (nr.op = opGe ∧ ((effNeg = false ∧ rel = 0 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 1 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = opGt ∧ ((effNeg = false ∧ rel = 1 ∧ aTid = nr.a1 ∧ bTid = nr.a0) ∨
        (effNeg = true ∧ rel = 0 ∧ aTid = nr.a0 ∧ bTid = nr.a1))) ∨
      (nr.op = NodeOp.eq.toUInt16 ∧ effNeg = false ∧ rel = 2 ∧ aTid = nr.a0 ∧ bTid = nr.a1))
    (htight01 : tight = 0 ∨ (tight = 1 ∧ isIntAtom = true))
    (htightOk :
      (h.kind = .le ∧ ((rel = 1 ∧ tight = 1) ∨ ((rel = 0 ∨ rel = 1 ∨ rel = 2) ∧ tight = 0))) ∨
      (h.kind = .lt ∧ rel = 1 ∧ tight = 0) ∨
      (h.kind = .eq ∧ rel = 2 ∧ tight = 0))
    (hsum : MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid acc4 h.terms) :
    DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h := by
  have hzInt : ∀ i < (acc4.map BitVec.toInt).length, (acc4.map BitVec.toInt).getD i 0 = 0 := by
    intro i hi; simp only [List.length_map, ha4L] at hi
    rw [show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map BitVec.toInt acc4 i 0#64,
      hz4 i hi]
  have hη : (⟨h.kind, h.terms⟩ : Linarith.LinHyp) = h := by cases h; rfl
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    have hnEq : nVars = 1 + vmapTids.length := by
      rw [hvmapLen]; exact (Nat.add_sub_of_le hnvPos).symm
    exact hnEq ▸ hvars k hk
  · unfold MatchAccEvalEq at hsum
    by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hsum ⊢
    · have hi := has0_int has0; simp only [hi, ↓reduceIte] at ha0S ha1S hcmp
      intro ival ctx hih h0 hctxV
      have hopOk : IsIntCmpOp nr.op := by
        rcases hcmp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
      refine ⟨curTid, effNeg, nr, hunw, hcurLt, hnr, har2, ha0S, ha1S, hopOk, fun hAtom => ?_⟩
      have hden := hsum ival ctx hih h0 hctxV
      rw [laei_zero _ (by simp [ha4L]; exact hnvPos) hzInt, Int.zero_add] at hden
      have hrel := order_rel_of_cmp (fun {x y} => Int.not_le) (fun {x y} => Int.not_lt)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcmp hAtom
      rw [← hη]; exact lfk_atom_holds_of_acc_zero_int hrel htightOk hden
    · intro R _ ival rval ctx hrh h0 hctxV
      let nval (tid : Nat) : R :=
        if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
      have hden := hsum R ival rval ctx hrh h0 hctxV
      rw [laer_zero _ (by simp [ha4L]; exact hnvPos) hzInt,
        Lean.Grind.AddCommMonoid.zero_add] at hden
      refine ⟨curTid, effNeg, nr, hunw, hcurLt, hnr, har2, ?_⟩
      cases hi : isIntAtom <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at ha0S ha1S hcmp
      · have hopOk : IsRealCmpOp nr.op := by
          rcases hcmp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
        right; refine ⟨ha0S, ha1S, hopOk, fun hAtom => ?_⟩
        have hna : nval aTid.toNat = rval aTid.toNat := by
          dsimp only [nval]; rcases haEq with rfl | rfl <;> simp [ha0S, ha1S]
        have hnb : nval bTid.toNat = rval bTid.toNat := by
          dsimp only [nval]; rcases hbEq with rfl | rfl <;> simp [ha0S, ha1S]
        have ht0 : tight = 0 := by
          rcases htight01 with rfl | ⟨_, ht⟩; · rfl
          · rw [hi] at ht; cases ht
        simp only [ht0, show (0 = 1) ↔ False by decide, ↓reduceIte, RealField.ofInt_zero,
          Lean.Grind.AddCommMonoid.zero_add] at hden
        change RealField.ofInt g * Linarith.denoteTerms ctx h.terms =
          RealField.ofInt scale * (nval aTid.toNat - nval bTid.toNat) at hden
        rw [hna, hnb] at hden
        have hrel := order_rel_of_cmp (fun {x y} => Std.not_le) (fun {x y} => Std.not_lt)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hcmp hAtom
        have hmatchR : (h.kind = .le ∧ (rel = 0 ∨ rel = 1 ∨ rel = 2)) ∨
            (h.kind = .lt ∧ rel = 1) ∨ (h.kind = .eq ∧ rel = 2) := by
          rcases htightOk with ⟨hk, ⟨_, ht1⟩ | ⟨hr012, _⟩⟩ | ⟨hk, hr1, _⟩ | ⟨hk, hr2, _⟩
          · omega
          · exact Or.inl ⟨hk, hr012⟩
          · exact Or.inr (Or.inl ⟨hk, hr1⟩)
          · exact Or.inr (Or.inr ⟨hk, hr2⟩)
        rw [← hη]
        exact lfk_atom_holds_of_acc_zero_real_scaled hsPos hgPos hrel hmatchR hden
      · have hopOk : IsIntCmpOp nr.op := by
          rcases hcmp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
        left; refine ⟨ha0S, ha1S, hopOk, fun hAtom => ?_⟩
        rcases hInt1 hi with ⟨hs1, hg1⟩
        have hna : nval aTid.toNat = RealField.ofInt (ival aTid.toNat) := by
          dsimp only [nval]; rcases haEq with rfl | rfl <;> simp [ha0S, ha1S]
        have hnb : nval bTid.toNat = RealField.ofInt (ival bTid.toNat) := by
          dsimp only [nval]; rcases hbEq with rfl | rfl <;> simp [ha0S, ha1S]
        change RealField.ofInt g * Linarith.denoteTerms ctx h.terms =
          RealField.ofInt (if tight = 1 then 1 else 0) +
            RealField.ofInt scale * (nval aTid.toNat - nval bTid.toNat) at hden
        rw [hs1, hg1, RealField.ofInt_one, Lean.Grind.Semiring.one_mul,
          Lean.Grind.Semiring.one_mul, hna, hnb, Lean.Grind.AddCommGroup.sub_eq_add_neg,
          ← Lean.Grind.AddCommMonoid.add_assoc, ← Lean.Grind.AddCommGroup.sub_eq_add_neg] at hden
        have hrel := order_rel_of_cmp (fun {x y} => Int.not_le) (fun {x y} => Int.not_lt)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hcmp hAtom
        have hrelR :
            (rel = 0 ∧ RealField.ofInt (R := R) (ival aTid.toNat) ≤
              RealField.ofInt (ival bTid.toNat)) ∨
            (rel = 1 ∧ RealField.ofInt (R := R) (ival aTid.toNat) <
              RealField.ofInt (ival bTid.toNat)) ∨
            (rel = 2 ∧ RealField.ofInt (R := R) (ival aTid.toNat) =
              RealField.ofInt (ival bTid.toNat)) := by
          rcases hrel with ⟨h0, hle⟩ | ⟨h1, hlt⟩ | ⟨h2, heq⟩
          · exact Or.inl ⟨h0, RealField.ofInt_le_iff.mpr hle⟩
          · exact Or.inr (Or.inl ⟨h1, RealField.ofInt_lt_iff.mpr hlt⟩)
          · exact Or.inr (Or.inr ⟨h2, congrArg RealField.ofInt heq⟩)
        rcases htightOk with ⟨hk, ⟨_, ht1⟩ | ⟨hr02, ht0⟩⟩ | ⟨hk, hr1, ht0⟩ | ⟨hk, hr2, ht0⟩
        · have hltZ : ival aTid.toNat < ival bTid.toNat := by
            rcases hrel with ⟨h0, _⟩ | ⟨_, hlt⟩ | ⟨h2, _⟩ <;> first | exact hlt | omega
          simp only [ht1, ↓reduceIte] at hden
          rw [← hη, hk]; exact lfk_atom_holds_of_acc_zero_real_tight hltZ hden
        · simp only [ht0, show (0 = 1) ↔ False by decide, ↓reduceIte, RealField.ofInt_zero,
            Lean.Grind.AddCommMonoid.zero_add] at hden
          rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrelR (Or.inl ⟨hk, hr02⟩) hden
        · simp only [ht0, show (0 = 1) ↔ False by decide, ↓reduceIte, RealField.ofInt_zero,
            Lean.Grind.AddCommMonoid.zero_add] at hden
          rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrelR (Or.inr (Or.inl ⟨hk, hr1⟩)) hden
        · simp only [ht0, show (0 = 1) ↔ False by decide, ↓reduceIte, RealField.ofInt_zero,
            Lean.Grind.AddCommMonoid.zero_add] at hden
          rw [← hη]; exact lfk_atom_holds_of_acc_zero_real hrelR (Or.inr (Or.inr ⟨hk, hr2⟩)) hden

public theorem match_mem_focus_arr {p0 pC pW accB : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nVars remB : Nat} {accWs : List (BitVec 64)} {R_hyp : Mem 64 → Prop}
    {fMode : Option (BitVec 64 × Nat × List (BitVec 32))} {F : Mem 64 → Prop} {m : Mem 64} :
    MatchAtomAccMem p0 pC pW accB in0 cert st nVars remB accWs R_hyp fMode F m ↔
      (array (t := i64) accB accWs ⋆
        (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆
          region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ MatchFastF fMode accWs F)) m := by
  unfold MatchAtomAccMem
  exact ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

private theorem match_mem_focus_hyp {p0 pC pW accB : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nVars remB : Nat} {accWs : List (BitVec 64)} {R_hyp : Mem 64 → Prop}
    {fMode : Option (BitVec 64 × Nat × List (BitVec 32))} {F : Mem 64 → Prop} {m : Mem 64}
    (h : MatchAtomAccMem p0 pC pW accB in0 cert st nVars remB accWs R_hyp fMode F m) :
    (bytes pC cert ⋆ R_hyp ⋆
      (bytes p0 in0 ⋆ bytes pW st.toBytes ⋆ array (t := i64) accB accWs ⋆
        region (accB + BitVec.ofNat 64 (8 * nVars)) remB ⋆ MatchFastF fMode accWs F)) m := by
  unfold MatchAtomAccMem at h; exact sep_cast h (by ac_rfl)

public theorem match_mem_of_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nVars scrLen : Nat} {R_hyp F : Mem 64 → Prop} {m : Mem 64}
    (hscr : 8 * nVars + 64 ≤ scrLen) (hfit : pS.toNat + scrLen < 2 ^ 64)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m) :
    ∃ accWs : List (BitVec 64), accWs.length = nVars ∧
      MatchAtomAccMem p0 pC pW pS in0 cert st nVars (scrLen - 8 * nVars) accWs R_hyp none F m := by
  have hreg : (region pS scrLen ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨accWs, hlen, hm1⟩ := region_carve_acc hscr hfit hreg
  exact ⟨accWs, hlen, by dsimp only [MatchAtomAccMem, MatchFastF]; exact sep_cast hm1 (by ac_rfl)⟩

public theorem match_mem_to_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {nVars scrLen : Nat} {accWs : List (BitVec 64)} {R_hyp F : Mem 64 → Prop}
    {m : Mem 64} (hscr : 8 * nVars + 64 ≤ scrLen) (hfit : pS.toNat + scrLen < 2 ^ 64)
    (haL : accWs.length = nVars)
    (hm : MatchAtomAccMem p0 pC pW pS in0 cert st nVars (scrLen - 8 * nVars) accWs R_hyp none F m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m := by
  dsimp only [MatchAtomAccMem, MatchFastF] at hm
  have h1 : (array (t := i64) pS accWs ⋆
      region (pS + BitVec.ofNat 64 (8 * nVars)) (scrLen - 8 * nVars) ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hr := acc_to_region hscr hfit haL h1
  exact sep_cast hr (by ac_rfl)

public theorem match_sub_step_eval {d : DagView} {vmapTids : List UInt32}
    {h : Linarith.LinHyp} {accJ : List (BitVec 64)}
    {nVars arithSort tight j : Nat} {scale g : Int} {aTid bTid : UInt32} {tvBv tcBv : BitVec 64}
    (hvmapLen : vmapTids.length = nVars - 1) (haJL : accJ.length = nVars)
    (hjLt : j < h.terms.length) (htvLt : tvBv.toNat < nVars)
    (htermJ : h.terms[j]'hjLt = ⟨tvBv.toNat, tcBv.toInt⟩)
    (hsubExact : (accJ.getD tvBv.toNat 0#64 - tcBv).toInt =
      (accJ.getD tvBv.toNat 0#64).toInt - tcBv.toInt)
    (hsumJ : MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid accJ (h.terms.take j)) :
    MatchAccEvalEq d vmapTids arithSort tight scale g aTid bTid
      (accJ.set tvBv.toNat (accJ.getD tvBv.toNat 0#64 - tcBv)) (h.terms.take (j + 1)) := by
  rw [List.take_succ_eq_append_getElem hjLt, htermJ]
  unfold MatchAccEvalEq at hsumJ ⊢
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hsumJ ⊢
  · intro ival ctx hih h0 hctxV
    have hctxV' : ∀ k < nVars - 1,
        ctx.get (k + 1) = (fun v => ival (vmapTids.getD (v - 1) 0).toNat) (k + 1) := by
      intro k hk; rw [← hvmapLen] at hk; simpa using hctxV k hk
    rw [denoteTerms_append_single, ← Int.add_assoc,
      Int.add_assoc _ (Linarith.denoteTerms ctx _) _,
      Int.add_comm (Linarith.denoteTerms ctx _) _, ← Int.add_assoc,
      laei_sub_term (fun v => ival (vmapTids.getD (v - 1) 0).toNat) ctx h0 hctxV' htvLt haJL
        hsubExact]
    exact hsumJ ival ctx hih h0 hctxV
  · intro R _ ival rval ctx hrh h0 hctxV
    let nval (tid : Nat) : R :=
      if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
    have hctxV' : ∀ k < nVars - 1,
        ctx.get (k + 1) = (fun v => nval (vmapTids.getD (v - 1) 0).toNat) (k + 1) := by
      intro k hk; rw [← hvmapLen] at hk; simpa [nval] using hctxV k hk
    rw [denoteTerms_append_single, ← Lean.Grind.AddCommMonoid.add_assoc,
      Lean.Grind.AddCommMonoid.add_assoc _ (Linarith.denoteTerms ctx _) _,
      Lean.Grind.AddCommMonoid.add_comm (Linarith.denoteTerms ctx _) _,
      ← Lean.Grind.AddCommMonoid.add_assoc,
      laer_sub_term (fun v => nval (vmapTids.getD (v - 1) 0).toNat) ctx h0 hctxV' htvLt haJL
        hsubExact]
    exact hsumJ R ival rval ctx hrh h0 hctxV

public theorem cmp_op_and_rhs_sort {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {curTid : Nat} {nr : NodeRec} {iiBv rawOp : BitVec 32} {opI opR : NodeOp} {kI kR : Nat}
    (hcurLt : curTid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? curTid = some nr) (har2 : nr.ar = .inline2)
    (ha0S : (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat =
      if (iiBv == 1#32) then .int else .real)
    (hopRaw : rawOp.toNat = nr.op.toNat)
    (hkI : kI = opI.toUInt16.toNat) (hkR : kR = opR.toUInt16.toNat)
    (hcI : opI = .intLe ∨ opI = .intLt ∨ opI = .intGe ∨ opI = .intGt ∨
      opI = .realLe ∨ opI = .realLt ∨ opI = .realGe ∨ opI = .realGt ∨ opI = .eq)
    (hcR : opR = .intLe ∨ opR = .intLt ∨ opR = .intGe ∨ opR = .intGt ∨
      opR = .realLe ∨ opR = .realLt ∨ opR = .realGe ∨ opR = .realGt ∨ opR = .eq)
    (hb : (rawOp == (if iiBv = 1#32 then BitVec.ofNat 32 kI else BitVec.ofNat 32 kR)) = true) :
    nr.op = (if (iiBv == 1#32) then opI.toUInt16 else opR.toUInt16) ∧
    (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = (if (iiBv == 1#32) then .int else .real) := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hb); rw [hopRaw] at h1
  by_cases h1b : iiBv = 1#32
  · have hi : (iiBv == 1#32) = true := beq_iff_eq.mpr h1b
    simp only [h1b, ↓reduceIte, hkI, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (Nat.lt_trans opI.toUInt16.toNat_lt (by decide : 2 ^ 16 < 2 ^ 32))] at h1
    rw [hi] at ha0S ⊢; simp only [↓reduceIte] at ha0S ⊢
    have ho : nr.op = opI.toUInt16 := UInt16.toNat_inj.mp h1
    exact ⟨ho, (cmp_rhs_sort_of_rawDagCtx hctx hcurLt hnr har2 ho hcI).trans ha0S⟩
  · have hi : (iiBv == 1#32) = false := beq_eq_false_iff_ne.mpr h1b
    simp only [h1b, ↓reduceIte, hkR, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (Nat.lt_trans opR.toUInt16.toNat_lt (by decide : 2 ^ 16 < 2 ^ 32))] at h1
    rw [hi] at ha0S ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at ha0S ⊢
    have ho : nr.op = opR.toUInt16 := UInt16.toNat_inj.mp h1
    exact ⟨ho, (cmp_rhs_sort_of_rawDagCtx hctx hcurLt hnr har2 ho hcR).trans ha0S⟩

public theorem wp_fwd_grp_P {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P : Tup Val ts → Prop} {body : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_mem P hbody hentry

public theorem bv64_hyp_off1 {j : Val i64} (hj : 8 * (2 + 2 * j.toNat) < 2 ^ 64) :
    (((1 : Val i64) + (j <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat = 8 * (1 + 2 * j.toNat) ∧
    (((2 : Val i64) + (j <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat = 8 * (2 + 2 * j.toNat) := by
  change ((1#64 + (j <<< 1#64)) <<< 3#64).toNat = _ ∧ ((2#64 + (j <<< 1#64)) <<< 3#64).toNat = _
  simp only [BitVec.shiftLeft_eq', show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (3#64 : BitVec 64).toNat = 3 from rfl,
    BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  omega



public theorem wp_match_lfk_zero_check {Γ : Env} {Q : Post [i64]} {X : XPost} {mlJ : Mem 64}
    {nvBv scratchPtr : Val i64} {accJ : List (BitVec 64)} {R : Mem 64 → Prop} {h1 h2 : _}
    (hnvLe : nvBv.toNat ≤ 0x04000001) (haJL : accJ.length = nvBv.toNat)
    (hmJ : (array (t := i64) scratchPtr accJ ⋆ R) mlJ)
    (hret0 : Q (0#64, ()) mlJ)
    (hret1 : (∀ i < nvBv.toNat, accJ.getD i 0#64 = 0#64) → Q (1#64, ()) mlJ) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun Js => .cons (fun q =>
        .let_ (Op.mk (.cmp .ult i64 .bool h1) (Arg.var q.1, Arg.var nvBv, ())) fun c0 =>
        .jnz (Arg.var c0.1)
          (.let_ (Op.mk (.mul i64) (Arg.var q.1, Arg.imm 8, ())) fun o =>
           .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o.1, ())) fun ap =>
           .load i64 (Arg.var ap.1) fun ld =>
           .let_ (Op.mk (.cmp .ne i64 .bool h2) (Arg.var ld, Arg.imm 0, ())) fun cn =>
           .jnz (Arg.var cn.1) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.add i64) (Arg.var q.1, Arg.imm 1, ())) fun vn =>
              .jump Js.1 (Arg.var vn.1, ())))
          (.ret (Arg.imm 1, ()))) .nil)
      (fun Js => .jump Js.1 (Arg.imm 0, ()))) mlJ := by
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) mlV =>
      mlJ = mlV ∧ v.toNat ≤ nvBv.toNat ∧ ∀ i < v.toNat, accJ.getD i 0#64 = 0#64)
    (fun (v, ()) _ => nvBv.toNat - v.toNat)
    (fun _ hJv => by
      c0_hfast_nogrp_nobound
      exact hJv (0#64, ()) mlJ ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun _ ⟨v, ⟨⟩⟩ mlV ⟨hmlEq, _hvLe', hzV⟩ ihV => ?_)
  subst hmlEq; try dsimp only [Blocks.get]; c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : v.toNat < nvBv.toNat := by
      dsimp only [Arg.val] at hvLtB; rw [BitVec.ult, decide_eq_true_eq] at hvLtB; exact hvLtB
    have hvFit : 8 * v.toNat < 2 ^ 64 := by
      have : v.toNat < 0x04000001 := Nat.lt_of_lt_of_le hvLt hnvLe; omega
    c0_hstraight
    refine wp_load_acc64 scratchPtr v.toNat (by omega) hmJ
      (by dsimp only [Arg.val]; rw [bv64_mul8_idx hvFit]) ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0) (fun hv0B => ?_)
    have hv0 : accJ.getD v.toNat 0#64 = 0#64 := bne_eq_false_iff_eq.mp hv0B
    c0_hfast_nogrp_nobound
    have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := by
      change (v + 1#64).toNat = _
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ihV (v + (1 : Val i64), ()) mlJ (by dsimp only; rw [hv1]; omega)
      ⟨rfl, by rw [hv1]; omega, fun i hi => ?_⟩
    rw [hv1] at hi
    by_cases hie : i = v.toNat
    · subst hie; exact hv0
    · exact hzV i (by omega)
  · have hvEq' : v.toNat = nvBv.toNat := by
      dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not] at hvGeB
      change ¬ v.toNat < nvBv.toNat at hvGeB; omega
    rw [hvEq'] at hzV; c0_hfast_nobound; exact hret1 hzV

public theorem wp_match_lfk_gcd_norm {Γ : Env} {Q : Post [i64]} {X : XPost} {m3 : Mem 64}
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec)
    {scaleBv nvBv scratchPtr : Val i64} {acc3 : List (BitVec 64)} {R : Mem 64 → Prop}
    {h1 h2 h3 h4 h5 h6 : _} {Jgn : Cont []}
    (hnvLe : nvBv.toNat ≤ 0x04000001)
    (hsc1 : 1 ≤ scaleBv.toNat) (hscHi : scaleBv.toNat < 0x04000000)
    (ha3L : acc3.length = nvBv.toNat) (hacc3B : LfkAccBnd acc3 nvBv.toNat)
    (hm3 : (array (t := i64) scratchPtr acc3 ⋆ R) m3)
    (hJgn : ∀ (m3' : Mem 64),
      (∃ (gBv : BitVec 64) (acc3' : List (BitVec 64)),
        1 ≤ gBv.toNat ∧ gBv.toNat < 0x04000000 ∧ (scaleBv = 1#64 → gBv = 1#64) ∧
        acc3'.length = nvBv.toNat ∧ (array (t := i64) scratchPtr acc3' ⋆ R) m3' ∧
        LfkAccBnd acc3' nvBv.toNat ∧
        ∀ i < nvBv.toNat, (acc3.getD i 0#64).toInt = (gBv.toNat : Int) * (acc3'.getD i 0#64).toInt)
      → Jgn () m3') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .sgt i64 .bool h1) (Arg.var scaleBv, Arg.imm 1, ())) fun c0 =>
       .jnz (Arg.var c0.1)
         (.group (sig := [[i64, i64]])
           (fun J1 => .cons (fun q =>
             .let_ (Op.mk (.cmp .ult i64 .bool h2) (Arg.var q.2.1, Arg.var nvBv, ())) fun c1 =>
             .jnz (Arg.var c1.1)
               (.let_ (Op.mk (.mul i64) (Arg.var q.2.1, Arg.imm 8, ())) fun o =>
                .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o.1, ())) fun ap =>
                .load i64 (Arg.var ap.1) fun ld =>
                .group (sig := [[i64]])
                  (fun _ => .cons (fun mq =>
                    .call (as := [i64, i64]) (bs := [i64]) "cpc_gcd64"
                      (Arg.var q.1, Arg.var mq.1, ()) fun gn =>
                    .let_ (Op.mk (.add i64) (Arg.var q.2.1, Arg.imm 1, ())) fun vn =>
                    .jump J1.1 (Arg.var gn.1, Arg.var vn.1, ())) .nil)
                  fun Jm =>
                  .let_ (Op.mk (.cmp .slt i64 .bool h3) (Arg.var ld, Arg.imm 0, ())) fun cs =>
                  .jnz (Arg.var cs.1)
                    (.let_ (Op.mk (.neg i64) (Arg.var ld, ())) fun nl =>
                     .jump Jm.1 (Arg.var nl.1, ()))
                    (.jump Jm.1 (Arg.var ld, ())))
               (.group (sig := [[i64]])
                 (fun _ => .cons (fun _ => .jump Jgn ()) .nil)
                 fun Jg2 =>
                 .let_ (Op.mk (.cmp .ugt i64 .bool h4) (Arg.var q.1, Arg.imm 1, ())) fun cg =>
                 .jnz (Arg.var cg.1)
                   (.group (sig := [[i64]])
                     (fun Jd => .cons (fun qd =>
                       .let_ (Op.mk (.cmp .ult i64 .bool h5) (Arg.var qd.1, Arg.var nvBv, ()))
                         fun cd =>
                       .jnz (Arg.var cd.1)
                         (.let_ (Op.mk (.mul i64) (Arg.var qd.1, Arg.imm 8, ())) fun od =>
                          .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var od.1, ())) fun apd =>
                          .load i64 (Arg.var apd.1) fun ld =>
                          .group (sig := [[]])
                            (fun _ => .cons (fun _ =>
                              .let_ (Op.mk (.add i64) (Arg.var qd.1, Arg.imm 1, ())) fun vdn =>
                              .jump Jd.1 (Arg.var vdn.1, ())) .nil)
                            fun Jdv =>
                            .let_ (Op.mk (.cmp .slt i64 .bool h6) (Arg.var ld, Arg.imm 0, ()))
                              fun csd =>
                            .jnz (Arg.var csd.1)
                              (.let_ (Op.mk (.mul i64) (Arg.var qd.1, Arg.imm 8, ())) fun o1 =>
                               .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o1.1, ()))
                                 fun ap1 =>
                               .let_ (Op.mk (.neg i64) (Arg.var ld, ())) fun nl1 =>
                               .let_ (Op.mk (.udiv 64) (Arg.var nl1.1, Arg.var q.1, ()))
                                 fun dv1 =>
                               .let_ (Op.mk (.neg i64) (Arg.var dv1.1, ())) fun nv1 =>
                               .store (Arg.var nv1.1) (Arg.var ap1.1) (.jump Jdv.1 ()))
                              (.let_ (Op.mk (.mul i64) (Arg.var qd.1, Arg.imm 8, ())) fun o2 =>
                               .let_ (Op.mk (.add i64) (Arg.var scratchPtr, Arg.var o2.1, ()))
                                 fun ap2 =>
                               .let_ (Op.mk (.udiv 64) (Arg.var ld, Arg.var q.1, ())) fun dv2 =>
                               .store (Arg.var dv2.1) (Arg.var ap2.1) (.jump Jdv.1 ())))
                         (.jump Jg2.1 (Arg.var qd.1, ()))) .nil)
                     (fun Jd => .jump Jd.1 (Arg.imm 0, ())))
                   (.jump Jg2.1 (Arg.var q.2.1, ())))) .nil)
           (fun J1 => .jump J1.1 (Arg.var scaleBv, Arg.imm 0, ())))
         (.jump Jgn ())) m3 := by
  c0_hstraight
  refine wp_jnz_split' (fun hgt1B => ?_) (fun _ => by
    c0_hfast_nogrp_nobound
    exact hJgn m3 ⟨1#64, acc3, by decide, by decide, fun _ => rfl, ha3L, hm3, hacc3B,
      fun i _ => by simp⟩)
  have hscGt1 : 1 < scaleBv.toInt := by
    simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.slt] using hgt1B
  have hscNe1 : scaleBv ≠ 1#64 := fun h => by rw [h] at hscGt1; exact absurd hscGt1 (by decide)
  refine wp_loop_inv (ts := [i64, i64])
    (fun (gBv, v, ()) mlG => mlG = m3 ∧ v.toNat ≤ nvBv.toNat ∧
      1 ≤ gBv.toNat ∧ gBv.toNat < 0x04000000 ∧
      ∀ i < v.toNat, gBv.toNat ∣ (acc3.getD i 0#64).toInt.natAbs)
    (fun (_, v, ()) _ => nvBv.toNat - v.toNat)
    (fun _ hJg0 => by
      c0_hfast_nogrp_nobound
      exact hJg0 (scaleBv, 0#64, ()) m3 ⟨rfl, Nat.zero_le _, hsc1, hscHi,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun _ ⟨gBv, v, ⟨⟩⟩ mlG ⟨hmlG, hvLeG, hg1, hgHi, hdvdG⟩ ihG => ?_)
  subst mlG; (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : v.toNat < nvBv.toNat := by
      dsimp only [Arg.val] at hvLtB; rw [BitVec.ult, decide_eq_true_eq] at hvLtB; exact hvLtB
    have hvFit : 8 * v.toNat < 2 ^ 64 := by
      have : v.toNat < 0x04000001 := Nat.lt_of_lt_of_le hvLt hnvLe; omega
    c0_hstraight
    refine wp_load_acc64 scratchPtr v.toNat (by omega) hm3
      (by dsimp only [Arg.val]; rw [bv64_mul8_idx hvFit]) ?_
    have havB := hacc3B v.toNat hvLt
    have habs := bv64_abs_i64 havB.1 havB.2
    refine wp_join_grp_mem
      (fun (magBv, ()) => magBv.toNat = (acc3.getD v.toNat 0#64).toInt.natAbs)
      (fun ⟨magBv, ⟨⟩⟩ hmag => ?_) (fun _ hJmag => ?_)
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
      dsimp only [cpcGcd64Spec]; c0_hfast_nogrp_nobound
      have hstep := lfk_gcd_step hg1 hgHi hmag hdvdG
      have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := by
        change (v + 1#64).toNat = _
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ihG (_, v + (1 : Val i64), ()) m3 (by dsimp only; rw [hv1]; omega)
        ⟨rfl, by rw [hv1]; omega, hstep.1, hstep.2.1, fun i hi => ?_⟩
      rw [hv1] at hi
      by_cases hie : i = v.toNat
      · subst hie; exact hstep.2.2.1
      · exact hstep.2.2.2 i (by omega)
    · c0_hstraight; refine wp_jnz_split' (fun hlt0B => ?_) (fun hge0B => ?_)
      · have hlt0 : (acc3.getD v.toNat 0#64).toInt < 0 := by
          simpa [Arg.val, BitVec.slt] using hlt0B
        c0_hfast_nogrp_nobound; exact hJmag (_, ()) (habs.1 hlt0)
      · have hge0 : 0 ≤ (acc3.getD v.toNat 0#64).toInt := by
          have h1 : ¬ (acc3.getD v.toNat 0#64).toInt < 0 := by
            simpa [Arg.val, BitVec.slt] using hge0B
          omega
        c0_hfast_nogrp_nobound; exact hJmag (_, ()) (habs.2 hge0)
  · have hvEqG : v.toNat = nvBv.toNat := by
      dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not] at hvGeB
      change ¬ v.toNat < nvBv.toNat at hvGeB; omega
    rw [hvEqG] at hdvdG
    refine wp_join_grp_m2 (ts := [i64])
      (fun _ m3' => ∃ (gO : BitVec 64) (acc3' : List (BitVec 64)),
        1 ≤ gO.toNat ∧ gO.toNat < 0x04000000 ∧ (scaleBv = 1#64 → gO = 1#64) ∧
        acc3'.length = nvBv.toNat ∧ (array (t := i64) scratchPtr acc3' ⋆ R) m3' ∧
        LfkAccBnd acc3' nvBv.toNat ∧
        ∀ i < nvBv.toNat, (acc3.getD i 0#64).toInt = (gO.toNat : Int) * (acc3'.getD i 0#64).toInt)
      (fun _ m' h' => by c0_hfast_nobound; exact hJgn m' h') (fun _ hJg2 => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by
      c0_hfast_nogrp_nobound
      exact hJg2 (v, ()) m3 ⟨1#64, acc3, by decide, by decide, fun _ => rfl, ha3L, hm3, hacc3B,
        fun i _ => by simp⟩)
    have hgNe0 : gBv ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; change gBv.toNat = 0 at this; omega
    refine wp_loop_inv (ts := [i64])
      (fun (vD, ()) mlD => vD.toNat ≤ nvBv.toNat ∧ ∃ accD : List (BitVec 64),
        accD.length = nvBv.toNat ∧ (array (t := i64) scratchPtr accD ⋆ R) mlD ∧
        (∀ i < nvBv.toNat, i < vD.toNat →
          (acc3.getD i 0#64).toInt = (gBv.toNat : Int) * (accD.getD i 0#64).toInt ∧
          -0x10000000000000 < (accD.getD i 0#64).toInt ∧
          (accD.getD i 0#64).toInt < 0x10000000000000) ∧
        (∀ i < nvBv.toNat, vD.toNat ≤ i → accD.getD i 0#64 = acc3.getD i 0#64))
      (fun (vD, ()) _ => nvBv.toNat - vD.toNat)
      (fun _ hJd0 => by
        c0_hfast_nogrp_nobound
        exact hJd0 (0#64, ()) m3 ⟨Nat.zero_le _, acc3, ha3L, hm3,
          fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ => rfl⟩)
      (fun _ ⟨vD, ⟨⟩⟩ mlD ⟨hvLeD, accD, haDL, hmD, hdoneD, hrestD⟩ ihD => ?_)
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
    · have hvLt : vD.toNat < nvBv.toNat := by
        dsimp only [Arg.val] at hvLtB; rw [BitVec.ult, decide_eq_true_eq] at hvLtB; exact hvLtB
      have hvFit : 8 * vD.toNat < 2 ^ 64 := by
        have : vD.toNat < 0x04000001 := Nat.lt_of_lt_of_le hvLt hnvLe; omega
      c0_hstraight
      refine wp_load_acc64 scratchPtr vD.toNat (by omega) hmD
        (by dsimp only [Arg.val]; rw [bv64_mul8_idx hvFit]) ?_
      have havEq : accD.getD vD.toNat 0#64 = acc3.getD vD.toNat 0#64 :=
        hrestD vD.toNat hvLt (Nat.le_refl _)
      have havB := hacc3B vD.toNat hvLt
      have hdiv := lfk_div_elem_exact (g := gBv) (av := acc3.getD vD.toNat 0#64)
        havB.1 havB.2 (hdvdG vD.toNat hvLt)
      refine wp_join_grp_m2
        (fun _ m1 => ∃ q : BitVec 64,
          (acc3.getD vD.toNat 0#64).toInt = (gBv.toNat : Int) * q.toInt ∧
          -0x10000000000000 < q.toInt ∧ q.toInt < 0x10000000000000 ∧
          (array (t := i64) scratchPtr (accD.set vD.toNat q) ⋆ R) m1)
        (fun _ m1 ⟨q, hqMul, hqLo, hqHi, hm1⟩ => ?_) (fun _ hJdv => ?_)
      · have hv1 : (vD + (1 : Val i64)).toNat = vD.toNat + 1 := by
          change (vD + 1#64).toNat = _
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        c0_hfast_nogrp_nobound
        refine ihD (vD + (1 : Val i64), ()) m1 (by dsimp only; rw [hv1]; omega)
          ⟨by rw [hv1]; omega, accD.set vD.toNat q, by simp [haDL], hm1,
           fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
        · rw [hv1] at hi2
          by_cases hie : i = vD.toNat
          · subst hie; rw [gd_eq_m2 _ _ _ _ (by omega)]; exact ⟨hqMul, hqLo, hqHi⟩
          · rw [gd_ne_m2 _ _ _ _ _ (Ne.symm hie)]; exact hdoneD i hi1 (by omega)
        · rw [hv1] at hi2
          rw [gd_ne_m2 _ _ _ _ _ (by omega)]; exact hrestD i hi1 (by omega)
      · c0_hstraight; refine wp_jnz_split' (fun hlt0B => ?_) (fun hge0B => ?_)
        · have hlt0 : (acc3.getD vD.toNat 0#64).toInt < 0 := by
            rw [← havEq]; simpa [Arg.val, BitVec.slt] using hlt0B
          c0_hstraight
          refine wp_store_acc64 scratchPtr vD.toNat (by omega) hmD
            (by dsimp only [Arg.val]; rw [bv64_mul8_idx hvFit]) fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1; rw [havEq] at hm1; c0_hfast_nogrp_nobound
          rcases hdiv.1 hlt0 with ⟨h1, h2, h3⟩
          exact hJdv () m1 ⟨_, h3, h1, h2, hm1⟩
        · have hge0 : 0 ≤ (acc3.getD vD.toNat 0#64).toInt := by
            have h1 : ¬ (acc3.getD vD.toNat 0#64).toInt < 0 := by
              rw [← havEq]; simpa [Arg.val, BitVec.slt] using hge0B
            omega
          c0_hstraight
          refine wp_store_acc64 scratchPtr vD.toNat (by omega) hmD
            (by dsimp only [Arg.val]; rw [bv64_mul8_idx hvFit]) fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1; rw [havEq] at hm1; c0_hfast_nogrp_nobound
          rcases hdiv.2 hge0 with ⟨h1, h2, h3⟩
          exact hJdv () m1 ⟨_, h3, h1, h2, hm1⟩
    · have hvEqD : vD.toNat = nvBv.toNat := by
        dsimp only [Arg.val] at hvGeB; rw [BitVec.ult, decide_eq_false_iff_not] at hvGeB
        change ¬ vD.toNat < nvBv.toNat at hvGeB; omega
      rw [hvEqD] at hdoneD; c0_hfast_nogrp_nobound
      exact hJg2 (vD, ()) mlD ⟨gBv, accD, hg1, hgHi, fun h => absurd h hscNe1, haDL, hmD,
        fun i hi => ⟨(hdoneD i hi hi).2.1, (hdoneD i hi hi).2.2⟩,
        fun i hi => (hdoneD i hi hi).1⟩

private theorem sep_lfast_ready_elim {fscr : BitVec 64} {nVars htCap remB : Nat}
    {htWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (LfkFastReady fscr nVars htCap remB htWs ⋆ R) m) :
    ∃ (dirty0 : List (BitVec 32)) (acc0 : List (BitVec 64)),
      dirty0.length = 256 ∧ acc0.length = nVars ∧ (∀ i < nVars, acc0.getD i 0#64 = 0#64) ∧
      (LfkFastScrAt fscr nVars htCap 0 0 remB dirty0 htWs acc0 ⋆ R) m := by
  obtain ⟨m1, m2, hdisj, hunion, ⟨d0, a0, hd0, ha0, hz0, hm1⟩, hm2⟩ := (sep_iff ..).mp h
  exact ⟨d0, a0, hd0, ha0, hz0, (sep_iff ..).mpr ⟨m1, m2, hdisj, hunion, hm1, hm2⟩⟩

public theorem sep_lfast_ready_intro {fscr : BitVec 64} {nVars htCap remB : Nat}
    {dirty0 htWs : List (BitVec 32)} {acc0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hd0 : dirty0.length = 256) (ha0 : acc0.length = nVars)
    (hz0 : ∀ i < nVars, acc0.getD i 0#64 = 0#64)
    (h : (LfkFastScrAt fscr nVars htCap 0 0 remB dirty0 htWs acc0 ⋆ R) m) :
    (LfkFastReady fscr nVars htCap remB htWs ⋆ R) m :=
  sep_mono (fun _ hm1 => ⟨dirty0, acc0, hd0, ha0, hz0, hm1⟩) h

public theorem fast_cleanup_dirty_done {nVars nd : Nat} {ok0 ok1 : BitVec 64}
    {acc0 acc1 : List (BitVec 64)} {dirty : List (BitVec 32)}
    (ha0L : acc0.length = nVars) (hcov : LfkDirtyCovers acc0 dirty nd 0)
    (hz0 : acc1.getD 0 0#64 = 0#64)
    (hdz : ∀ i < nd, (dirty.getD i 0#32).toNat < nVars →
      acc1.getD (dirty.getD i 0#32).toNat 0#64 = 0#64)
    (hsub : ∀ v < nVars, acc1.getD v 0#64 = 0#64 ∨ acc1.getD v 0#64 = acc0.getD v 0#64)
    (hok : ok1 = 1#64 → ok0 = 1#64 ∧ ∀ v < nVars, acc1.getD v 0#64 = acc0.getD v 0#64) :
    (∀ v < nVars, acc1.getD v 0#64 = 0#64) ∧
    (ok1 = 1#64 → ok0 = 1#64 ∧ ∀ v < nVars, acc0.getD v 0#64 = 0#64) := by
  have hall : ∀ v < nVars, acc1.getD v 0#64 = 0#64 := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact hz0
    · by_cases h1 : acc1.getD v 0#64 = 0#64
      · exact h1
      · have heq : acc1.getD v 0#64 = acc0.getD v 0#64 := (hsub v hv).resolve_left h1
        have hne0 : acc0.getD v 0#64 ≠ 0#64 := heq ▸ h1
        rcases hcov rfl v (by omega) (by omega) hne0 with ⟨i, hi, hdi⟩
        have hz := hdz i hi (by omega); rwa [hdi] at hz
  exact ⟨hall, fun h1 => ⟨(hok h1).1, fun v hv => ((hok h1).2 v hv).symm.trans (hall v hv)⟩⟩

public theorem bv64_mul4_idx_m2 {v : BitVec 64} (hv : 4 * v.toNat < 2 ^ 64) :
    v * (4 : Val i64) = BitVec.ofNat 64 (4 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (v * 4#64).toNat = (BitVec.ofNat 64 (4 * v.toNat)).toNat
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]; omega

public theorem cpc_match_lfk_unify {workPtr : Val i64} {atomTid : Val i32}
    {negAndSort vmapPtr hypPtr scratchPtr : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSpec : cpcMatchLfkAtomSpec (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ())
      m Q X) :
    let fmBv := (negAndSort >>> 2) &&& 1#64
    let arithSort := ((negAndSort >>> 1) &&& 1#64).toNat
    let nVars := (negAndSort >>> 32).toNat
    let neg := (negAndSort &&& 1#64) != 0#64
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (accB lcmScr : BitVec 64) (scrLen remB lcmLen : Nat)
      (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
      (R_hyp ScrInit F F_lcm : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ atomTid.toNat < d.nNodes ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat, R_hyp = emp ∧ hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (if fmBv ≠ 0#64 then accB + ((negAndSort >>> (32 : Nat)) <<< (3 : Nat)) else scratchPtr) =
        lcmScr ∧
      lcmScr.toNat ≥ workPtr.toNat ∧
      lcmScr.toNat + lcmLen = workPtr.toNat + workLen.toNat ∧
      (fmBv = 0#64 → fMode = none ∧ accB = scratchPtr ∧ lcmScr = scratchPtr ∧
        lcmLen = scrLen ∧ remB = scrLen - 8 * nVars ∧ ScrInit = region scratchPtr scrLen ∧
        F_lcm = F ∧ scratchPtr.toNat ≥ workPtr.toNat ∧ 8 * nVars + 64 ≤ scrLen ∧
        scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
        scratchPtr.toNat + 8 * nVars + remB = workPtr.toNat + workLen.toNat) ∧
      (fmBv ≠ 0#64 → ∃ htCap htWs, fMode = some (scratchPtr, htCap, htWs) ∧
        16 ≤ htCap ∧ htCap ≤ 0x1000000 ∧ htWs.length = htCap ∧ 64 ≤ remB ∧
        accB = scratchPtr + BitVec.ofNat 64 (1056 + 4 * htCap) ∧
        lcmLen = remB ∧ ScrInit = LfkFastReady scratchPtr nVars htCap remB htWs ∧
        scratchPtr.toNat ≥ workPtr.toNat ∧
        scratchPtr.toNat + (1056 + 4 * htCap + 8 * nVars) + remB = workPtr.toNat + workLen.toNat ∧
        ∃ dirty0 acc0, dirty0.length = 256 ∧ acc0.length = nVars ∧
          (∀ i < nVars, acc0.getD i 0#64 = 0#64) ∧
          (array (t := i64) scratchPtr [0#64, 0#64, BitVec.ofNat 64 (htCap - 1),
             BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
           (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
            array (t := i32) (scratchPtr + 32#64) dirty0 ⋆
            array (t := i32) (scratchPtr + 1056#64) htWs ⋆
            array (t := i64) accB acc0 ⋆ region lcmScr lcmLen ⋆ F)) m ∧
          (∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
            region lcmScr lcmLen ⋆ F_lcm) m' →
            MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc0
              R_hyp fMode F m' ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
              ScrInit ⋆ F) m')) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆ ScrInit ⋆ F) m ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
        region lcmScr lcmLen ⋆ F_lcm) m ∧
      (∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
        region lcmScr lcmLen ⋆ F_lcm) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
          ScrInit ⋆ F) m') ∧
      (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
          ScrInit ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h) →
        Q (r, ()) m') := by
  dsimp only; unfold cpcMatchLfkAtomSpec at hSpec
  by_cases hfm : ((negAndSort >>> 2) &&& 1#64) = 0#64
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, vmapOff, hypBs, h, scrLen, R_hyp, F,
      hctx, hwFit, hstEq, hnvPos, hnvLe, hatomLt, hvmPtr, hvmBnd, hhDec, hhypScr, hm, hQ⟩
    have hscrGe : scratchPtr.toNat ≥ workPtr.toNat := by
      rcases hhypScr with ⟨_, _, h1, _⟩ | ⟨_, _, _, _, _, h1, _⟩ <;> exact h1
    have hscrMin : 8 * (negAndSort >>> 32).toNat + 64 ≤ scrLen := by
      rcases hhypScr with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ <;> exact h1
    have hscrEnd : scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat := by
      rcases hhypScr with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, h1⟩ <;> exact h1
    have hhypCase : (hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
        (∃ hypOff : Nat, R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + hypOff) ∧
          c.header.layout.auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (c.header.layout.auxOff + hypOff)).take hypBs.length) := by
      rcases hhypScr with ⟨h1, h2, _⟩ | ⟨ho, h1, h2, h3, h4, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨ho, h1, h2, h3, h4⟩
    exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, vmapOff, hypBs, h,
      scratchPtr, scratchPtr, scrLen, scrLen - 8 * (negAndSort >>> 32).toNat, scrLen, none,
      R_hyp, region scratchPtr scrLen, F, F,
      hctx, hwFit, hstEq, hnvPos, hnvLe, hatomLt, hvmPtr, hvmBnd, hhDec, hhypCase,
      by simp [hfm], hscrGe, hscrEnd,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hscrGe, hscrMin, hscrEnd, by omega⟩,
      fun hne => absurd hfm hne, hm, hm, fun _ h1 => h1, hQ⟩
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, vmapOff, hypBs, h, htCap, remB, htWs, R_hyp, F,
      hctx, hwFit, hstEq, hnvPos, hnvLe, hatomLt, hvmPtr, hvmBnd, hhDec,
      ⟨hhtLo, hhtHi, hhtL, hrem64, hfscrGe, hfscrEnd⟩, hhypCase, hm, hQ⟩
    let nVars := (negAndSort >>> 32).toNat
    let accOff := 1056 + 4 * htCap
    let accB := scratchPtr + BitVec.ofNat 64 accOff
    let lcmScr := accB + BitVec.ofNat 64 (8 * nVars)
    have hregP : scratchPtr + BitVec.ofNat 64 (accOff + 8 * nVars) = lcmScr := by
      dsimp only [lcmScr, accB]; rw [ptr_add_ofNat_assoc]
    have hnvSh3 : ((negAndSort >>> (32 : Nat)) <<< (3 : Nat)) = BitVec.ofNat 64 (8 * nVars) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by dsimp only [nVars]; omega)]
      dsimp only [nVars]; omega
    have hlcmNat : lcmScr.toNat = scratchPtr.toNat + (accOff + 8 * nVars) := by
      rw [← hregP, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [accOff, nVars]; omega),
        Nat.mod_eq_of_lt (by dsimp only [accOff, nVars]; omega)]
    have hmReady : (LfkFastReady scratchPtr nVars htCap remB htWs ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆ F)) m :=
      sep_cast hm (by ac_rfl)
    rcases sep_lfast_ready_elim hmReady with ⟨dirty0, acc0, hd0L, ha0L, hz0, hm1⟩
    unfold LfkFastScrAt at hm1; dsimp only at hm1; rw [hregP] at hm1
    let F_lcm : Mem 64 → Prop :=
      array (t := i64) scratchPtr
        [BitVec.ofNat 64 0, BitVec.ofNat 64 0,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 accOff] ⋆
      array (t := i32) (scratchPtr + 32#64) dirty0 ⋆
      array (t := i32) (scratchPtr + 1056#64) htWs ⋆
      array (t := i64) accB acc0 ⋆ F
    have hBack : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
        region lcmScr remB ⋆ F_lcm) m' →
        MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc0 R_hyp
          (some (scratchPtr, htCap, htWs)) F m' ∧
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
          LfkFastReady scratchPtr nVars htCap remB htWs ⋆ F) m' := by
      intro m' hm'
      have hcov0 : LfkDirtyCovers acc0 dirty0 0 0 :=
        lfkDirtyCovers_zero (by rw [ha0L]; exact hz0)
      have hmMF := sep_mfast_intro (Nat.zero_le _) (Nat.zero_le _) hd0L hcov0
        (sep_cast hm' (by
            dsimp (config := { zeta := false }) only [F_lcm, accOff, accB]; ac_rfl) :
          (array (t := i64) scratchPtr [BitVec.ofNat 64 0, BitVec.ofNat 64 0,
             BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
           array (t := i32) (scratchPtr + 32#64) dirty0 ⋆
           array (t := i32) (scratchPtr + 1056#64) htWs ⋆ F ⋆
           (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆
            array (t := i64) accB acc0 ⋆ region lcmScr remB)) m')
      have hmAcc : MatchAtomAccMem in0Ptr certPtr workPtr accB in0 cert st nVars remB acc0 R_hyp
          (some (scratchPtr, htCap, htWs)) F m' := by
        unfold MatchAtomAccMem
        exact sep_cast hmMF (by dsimp only [lcmScr]; rw [Nat.mul_comm 8 nVars]; ac_rfl)
      have hmR1 : (LfkFastScrAt scratchPtr nVars htCap 0 0 remB dirty0 htWs acc0 ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ R_hyp ⋆ F)) m' := by
        unfold LfkFastScrAt; dsimp only; rw [hregP]
        exact sep_cast hm' (by
          dsimp (config := { zeta := false }) only [F_lcm, accOff, accB]; ac_rfl)
      have hmR2 := sep_lfast_ready_intro hd0L ha0L hz0 hmR1
      exact ⟨hmAcc, sep_cast hmR2 (by ac_rfl)⟩
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, vmapOff, hypBs, h,
      accB, lcmScr, 0, remB, remB, some (scratchPtr, htCap, htWs),
      R_hyp, LfkFastReady scratchPtr nVars htCap remB htWs, F, F_lcm,
      hctx, hwFit, hstEq, hnvPos, hnvLe, hatomLt, hvmPtr, hvmBnd, hhDec, hhypCase,
      by simp [hfm, hnvSh3, lcmScr], by rw [hlcmNat]; omega, by rw [hlcmNat]; omega,
      fun h0 => absurd h0 hfm,
      fun _ => ⟨htCap, htWs, rfl, hhtLo, hhtHi, hhtL, hrem64, rfl, rfl, rfl, hfscrGe, hfscrEnd,
        dirty0, acc0, hd0L, ha0L, hz0,
        sep_cast hm1 (by dsimp (config := { zeta := false }) only [accOff, accB]; ac_rfl), hBack⟩,
      hm, sep_cast hm1 (by
        dsimp (config := { zeta := false }) only [F_lcm, accOff, accB]; ac_rfl),
      fun m' hm' => (hBack m' hm').2, hQ⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
