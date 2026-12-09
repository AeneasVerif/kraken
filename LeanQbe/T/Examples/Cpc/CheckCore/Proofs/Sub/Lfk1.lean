/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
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
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 1 (`Sub.Lfk1`)
FrameCalc `<= std3` WP proofs for `cpc_lin_read_const` and `cpc_lin_accum_expr`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
  LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
  LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.GrindCheckers
  LeanQbe.T.Examples.GrindCheckers.Linarith LeanQbe.T.Examples.Cpc.CheckCore.Src
  LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk LeanQbe.T.Examples.Cpc.CheckCore.Spec
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
  LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

public section
/-! ## 1. Pure BitVec & Signed Shift Helpers -/

private theorem lc_unp {x : BitVec 64} (hx : x.toNat < 0x20000000000000) : ((1#64 ||| (x <<< 1#64))
    >>> 1#64).toNat = x.toNat := by
  change ((1#64 ||| (x <<< (1 : Nat))) >>> (1 : Nat)).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : x.toNat * 2 < 2 ^ 64)]
  have hor : 1 ||| x.toNat * 2 = x.toNat * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      have h1 : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit_lt_two_pow]; exact Nat.one_lt_two_pow (by omega)
      rw [h1, Bool.false_or, show x.toNat * 2 + 1 = 2 * x.toNat + 1 by omega,
        show x.toNat * 2 = 2 * x.toNat by omega]
      simp [Nat.testBit_succ, show (2 * x.toNat + 1) / 2 = x.toNat by omega]
  change (1 ||| x.toNat * 2) / 2 = x.toNat; rw [hor]; omega
private theorem lp_pos {mag : UInt64} (hLt : mag.toNat < 0x10000000000000) :
    let r := 1#64 ||| ((mag.toBitVec + 0x10000000000000#64) <<< 1#64)
    (r >>> 1#64).toNat < 0x20000000000000 ∧
    ((r >>> 1#64).toNat : Int) - 0x10000000000000 = (mag.toNat : Int) ∧
    -0x10000000000000 < (mag.toNat : Int) ∧ (mag.toNat : Int) < 0x10000000000000 := by
  dsimp only
  have hadd : (mag.toBitVec + 0x10000000000000#64).toNat = mag.toNat + 0x10000000000000 := by
    rw [BitVec.toNat_add]; change (mag.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
  rw [lc_unp (by omega), hadd]; omega
private theorem lp_neg {mag : UInt64}
    (hPos : 0 < mag.toNat) (hLt : mag.toNat < 0x10000000000000) :
    let r := 1#64 ||| ((0x10000000000000#64 - mag.toBitVec) <<< 1#64)
    (r >>> 1#64).toNat < 0x20000000000000 ∧
    ((r >>> 1#64).toNat : Int) - 0x10000000000000 = -(mag.toNat : Int) ∧
    -0x10000000000000 < -(mag.toNat : Int) ∧ -(mag.toNat : Int) < 0x10000000000000 := by
  dsimp only
  have hsub : (0x10000000000000#64 - mag.toBitVec).toNat = 0x10000000000000 - mag.toNat := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - mag.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
  rw [lc_unp (by omega), hsub]; omega
private theorem add_i64_exact {a b : BitVec 64} (hlo : -(2 ^ 62 : Int) ≤ a.toInt + b.toInt) (hhi :
    a.toInt + b.toInt < 2 ^ 62) : (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
private theorem neg_i64_exact {a : BitVec 64} (hlo : -(2 ^ 62 : Int) < a.toInt) (hhi : a.toInt < 2
    ^ 62) : (-a).toInt = -a.toInt := by
  rw [BitVec.toInt_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)
private theorem sub_off_i64 {r : BitVec 64} (hr : r.toNat < 0x20000000000000) : (r -
    0x10000000000000#64).toInt = (r.toNat : Int) - 0x10000000000000 := by
  rw [BitVec.toInt_sub]
  have h1 : r.toInt = (r.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h2 : (0x10000000000000#64 : BitVec 64).toInt = 0x10000000000000 := by decide
  rw [h1, h2]; exact Int.bmod_eq_of_le (by omega) (by omega)
private theorem gt_neg52 {x : BitVec 64} (h : BitVec.sle x (-4503599627370496#64) = false) :
    -0x10000000000000 < x.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ x.toInt ≤ -4503599627370496 at h; omega
private theorem lt_pos52 {x : BitVec 64} (h : BitVec.sle 4503599627370496#64 x = false) : x.toInt <
    0x10000000000000 := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ 4503599627370496 ≤ x.toInt at h; omega
private theorem and1_ne0 {x : BitVec 64} (hne : (x &&& 1#64) ≠ 0#64) : (x &&& 1#64) = 1#64 := by
  have hm : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq; rw [hm]
  have : x.toNat % 2 ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl))
  change x.toNat % 2 = 1; omega
private theorem bv64_shl2_one_add {v : Val i64} (hv : 4 * (1 + v.toNat) < 2 ^ 64) : ((1 + v) <<<
    OfNat.ofNat 2).toNat = 4 * (1 + v.toNat) := by
  change ((1#64 + v) <<< 2#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (2#64).toNat = 2 from rfl, BitVec.toNat_shiftLeft,
    BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq]; omega
private theorem zext32_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem wp_join_grp {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val
    ts → Mem 64 → Prop) (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m') (hentry : ∀ J : Cont ts,
    (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) : wp Γ Q X (.group (sig := [ts])
    (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc; exact hentry J fun xs m' hp => hc.1 xs m' (hbody xs m' hp)
private theorem wp_join_grp_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun xs m' => m' = m ∧ P xs) (fun xs _ ⟨h, hp⟩ => h ▸ hbody xs hp) (fun J hJ =>
    hentry J fun xs hp => hJ xs m ⟨rfl, hp⟩)
/-! ## 2. Call Wrappers, `RawDagCtx` Typing, & `cpc_lin_read_const_wp` -/

private theorem wp_aux32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hAux32 :
    Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val
    Cont rs} {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop} (hm : (bytes
    base bs ⋆ R) m) (hsub : aBase.val = base + BitVec.ofNat 64 baseByte) (hfit : base.toNat +
    bs.length < 2 ^ 64) (hbnd : baseByte + aOff.val.toNat + 4 ≤ bs.length) (hk : wp Γ Q X (k
    (auxRd32 bs (baseByte + aOff.val.toNat), ())) m) : wp Γ Q X (Expr.call (as := [i64, i64])
    "cpc_aux_rd32" (aBase, aOff, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hAux32 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩
private theorem wp_spack {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k :
    Tup Val [i64] → Expr Val Cont rs} {in0 cert : List UInt8} {R : Mem 64 → Prop} (hdag :
    RawDagFramed true aIn0.val in0 aCert.val cert) (hm : (bytes aIn0.val in0 ⋆ bytes aCert.val cert
    ⋆ R) m) (hnid : aNid.val.toNat < rawNodeBound true in0 cert) (hsid : (rawNodeRec in0 cert
    aNid.val.toNat).sort_id.toNat < rawSortBound true in0 cert) (hk : wp Γ Q X (k (rawNodeSpack in0
    cert aNid.val.toNat, ())) m) : wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_spack"
    (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  have hmB : (cpcBufs true aIn0.val in0 aCert.val cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  exact hSpack _ m _ X ⟨true, in0, cert, R, hdag, hnid, hsid, hmB, hk⟩
private theorem wp_naddr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hAddr :
    Γ.Has "cpc_node_addr" cpcNodeAddrSpec) {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64
    → Prop} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m) (haIn0 :
    aIn0.val = p0) (haCert : aCert.val = pC) (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hk : wp Γ Q X (k (rawNodeAddr p0 pC in0 cert aNid.val.toNat, ())) m) : wp Γ Q X (Expr.call (as
    := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  have hmBufs : (cpcBufs true p0 in0 pC cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hAddr _ m _ X ⟨true, in0, cert, R, hdag, hnid, hmBufs, hk⟩
private theorem wp_load_nr_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} {p0
    pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat} {a : Arg Val i64} {k :
    Val i32 → Expr Val Cont rs} (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆
    bytes pC cert ⋆ R) m) (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC
    in0 cert nid) (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a0) m) : wp Γ Q X (.load i32 a k) m
    := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_zero rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert nid).slice_a0 hk
private theorem wp_load_nr_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} {p0
    pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat} {a : Arg Val i64} {k :
    Val i32 → Expr Val Cont rs} (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆
    bytes pC cert ⋆ R) m) (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC
    in0 cert nid + 4#64) (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a1) m) : wp Γ Q X (.load i32 a
    k) m := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_off 4 rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert nid).slice_a1 hk
private theorem wp_load_nr_op_ar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0
    ⋆ bytes pC cert ⋆ R) m) (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0
    pC in0 cert nid + 8#64) (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).op_ar) m) : wp Γ Q X (.load
    i32 a k) m := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_off 8 rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert
    nid).slice_op_ar hk
private theorem dagView_nodeRec?_of_lt {p : Prob} {c : Cert} {nid : Nat} (h : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  dsimp only [DagView.nNodes] at h; unfold DagView.nodeRec?
  by_cases h1 : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [h1]⟩
  · have h2 : nid - p.nodes.size < c.nodesX.size := by omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [h1, h2]⟩
private theorem validateNodeTableMode?_at (mode : WfMode)
    (pool : Array UInt32) (lits : Array UInt64) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) (syR : Array SymRec) :
    ∀ (rs : List NodeRec) (acc out : Array ValidNodeInfo), validateNodeTableMode? mode pool lits
      sorts syms syR rs acc = some out → ArrayPrefix acc out ∧ out.size = acc.size + rs.length ∧ ∀
      k (hk : k < rs.length), ∃ pref info, pref.size = acc.size + k ∧ ArrayPrefix pref out ∧
      out[acc.size + k]? = some info ∧ validateNodeRecMode? mode pool lits sorts syms syR pref
      (rs[k]'hk) = some info
  | [], acc, out, h => by
    cases mode <;> simp [validateNodeTableMode?, validateNodeTable?] at h
    all_goals (subst h; exact ⟨⟨Nat.le_refl _, fun _ hi => Array.getElem?_eq_getElem hi⟩, by simp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
  | r :: rs, acc, out, h => by
    have hcons : (match validateNodeRecMode? mode pool lits sorts syms syR acc r with
        | none => none
        | some info =>
          validateNodeTableMode? mode pool lits sorts syms syR rs (acc.push info)) =
        some out := by
      cases mode
      · simp only [validateNodeTableMode?, validateNodeTable?, validateNodeRecMode?] at h ⊢
        exact h
      · exact h
    cases hr : validateNodeRecMode? mode pool lits sorts syms syR acc r with
    | none => simp [hr] at hcons
    | some info =>
      simp only [hr] at hcons
      rcases validateNodeTableMode?_at mode pool lits sorts syms syR rs (acc.push info) out
        hcons with ⟨hp1, hsz1, hitems⟩
      have hp0 : ArrayPrefix acc (acc.push info) :=
        ⟨by rw [Array.size_push]; omega, fun i hi => by
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_lt
            hi]⟩
      have hpfx := arrayPrefix_trans hp0 hp1
      refine ⟨hpfx, by rw [hsz1, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        have hget : out[acc.size]? = some info := by
          have h1 := hp1.2 acc.size (by rw [Array.size_push]; omega)
          rwa [Array.getElem_push_eq] at h1
        exact ⟨acc, info, by omega, hpfx, by simpa using hget, hr⟩
      | succ k' =>
        rcases hitems k' (Nat.lt_of_succ_lt_succ hk) with ⟨pref, info', hpsz, hppfx, hget', hres'⟩
        rw [Array.size_push] at hpsz hget'; exact ⟨pref, info', by omega, hppfx,
          by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hget', hres'⟩
section DagHelpers
variable {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
  UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array
  ValidNodeInfo}
private theorem dag_node_val
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let d : DagView := ⟨p, c⟩; ∃ (sorts : Array SmtSort) (syms : Array (SymKind × FunSig))
      (syR : Array SymRec) (pref : Array ValidNodeInfo) (info : ValidNodeInfo),
      pref.size = nid ∧ (∀ cid (hc : cid < pref.size), pref[cid].sort = d.nodeSortExt cid) ∧
      info.sort = d.nodeSortExt nid ∧
      validateNodeRecMode? wfMode (d.poolForNode nid) (d.litsForNode nid)
        sorts syms syR pref nr = some info := by
  dsimp only; have hinv := rawDagCtx_inv hctx; have haSz : aNd.size = (⟨p, c⟩ : DagView).nNodes :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnodeP := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have hvt := hctx.2.2.2.1
  have htables : ∃ pSorts pSyms pNodes, validateNodeTableMode? wfMode p.pool p.lits pSorts pSyms
    p.syms p.nodes.toList #[] = some pNodes ∧ validateNodeTableMode? wfMode c.poolX c.litsX aSr aSy
    (p.syms ++ c.symsX) c.nodesX.toList pNodes = some aNd := by
    cases wfMode with
    | qfBasic =>
      rcases (⟨p, c⟩ : DagView).validateTables?_inv hvt with ⟨_, pSorts, pSyms, pNodes, hvp, _, _,
        hnC, _, _, _, _, _, _, _⟩
      rcases validateProbTables?_inv hvp with ⟨_, _, _, _, _, _, _, _, hnP, _, _⟩
      exact ⟨pSorts, pSyms, pNodes, by simpa only [validateNodeTableMode?] using hnP,
        by simpa only [validateNodeTableMode?] using hnC⟩
    | fullDtQuant =>
      simp only [validateDagTablesMode?] at hvt
      cases hcWfB : c.wellFramedB
      · simp [hcWfB] at hvt
      · simp only [hcWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
          at hvt
        cases hvp : validateProbTablesMode? .fullDtQuant p with
        | none => simp [hvp] at hvt | some pt =>
        rcases pt with ⟨pSorts, pSyms, pNodes⟩; simp only [hvp] at hvt
        cases hsC : resolveSortTableMode? .fullDtQuant c.sortsX.toList pSorts with
        | none => simp [hsC] at hvt | some aS =>
        simp only [hsC] at hvt
        cases hsyC : resolveSymTableMode? .fullDtQuant c.poolX aS c.symsX.toList pSyms with
        | none => simp [hsyC] at hvt | some aSy' =>
        simp only [hsyC] at hvt
        cases hnC : validateNodeTableMode? .fullDtQuant c.poolX c.litsX aS aSy' (p.syms ++ c.symsX)
            c.nodesX.toList pNodes with
        | none => simp [hnC] at hvt | some aN =>
        simp only [hnC] at hvt
        rcases Prod.mk.inj (Option.some.inj hvt) with ⟨rfl, hp2⟩
        rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
        simp only [validateProbTablesMode?] at hvp
        cases hpWfB : p.wellFramedB
        · simp [hpWfB] at hvp
        · simp only [hpWfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
            at hvp
          cases hsP : resolveSortTableMode? .fullDtQuant p.sorts.toList #[] with
          | none => simp [hsP] at hvp | some pS =>
          simp only [hsP] at hvp
          cases hsyP : resolveSymTableMode? .fullDtQuant p.pool pS p.syms.toList #[] with
          | none => simp [hsyP] at hvp | some pSy =>
          simp only [hsyP] at hvp
          cases hdtB : dtDeclsWfWithTablesB pS pSy p.dt
          · simp [hdtB] at hvp
          · simp only [hdtB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvp
            cases hnP : validateNodeTableMode? .fullDtQuant p.pool p.lits pS pSy p.syms
                p.nodes.toList #[] with
            | none => simp [hnP] at hvp | some pN =>
            simp only [hnP] at hvp
            cases habB : (allBoolNodeIdsB pN p.asserts.toList &&
                allBoolNodeIdsB pN p.lemmas.toList)
            · simp [habB] at hvp
            · simp only [habB, ↓reduceIte] at hvp
              rcases Prod.mk.inj (Option.some.inj hvp) with ⟨rfl, hp3⟩
              rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩; exact ⟨pS, pSy, pN, hnP, hnC⟩
  rcases htables with ⟨pSorts, pSyms, pNodes, hnP, hnC⟩
  rcases validateNodeTableMode?_at wfMode p.pool p.lits pSorts pSyms p.syms
    p.nodes.toList #[] pNodes hnP with ⟨_, hpNodesSz0, hpItems⟩
  rcases validateNodeTableMode?_at wfMode c.poolX c.litsX aSr aSy (p.syms ++ c.symsX)
    c.nodesX.toList pNodes aNd hnC with ⟨hpfxPN, _, hcItems⟩
  have hpNodesSz : pNodes.size = p.nodes.size := by simpa using hpNodesSz0
  by_cases hlt : nid < p.nodes.size
  · rcases hpItems nid (by simpa using hlt) with ⟨pref, info, hpsz, hpfxP, hgetP, hvn⟩
    simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hpsz hgetP hvn
    simp only [DagView.nodeRec?, hlt, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    have hpfxAll := arrayPrefix_trans hpfxP hpfxPN; have hgetAll : aNd[nid]'(by omega) = info := by
      have h1 := hpfxPN.2 nid (by omega)
      have h2 : pNodes[nid]'(by omega) = info := Option.some.inj ((Array.getElem?_eq_getElem
        (by omega)).symm.trans hgetP)
      rw [Array.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj (h1.trans (congrArg some h2))
    refine ⟨pSorts, pSyms, p.syms, pref, info, hpsz, fun cid hc => ?_,
      by rw [← hgetAll, (hnodeP nid (by omega)).2.1],
      by simpa [DagView.poolForNode, DagView.litsForNode, hlt] using hvn⟩
    rw [← arrayPrefix_getElem hpfxAll (by omega), (hnodeP cid (by omega)).2.1]
  · have hltX : nid - p.nodes.size < c.nodesX.size := by dsimp only [DagView.nNodes] at hnid; omega
    rcases hcItems (nid - p.nodes.size) (by simpa using hltX) with ⟨pref, info, hpsz, hpfxAll,
      hgetAll?, hvn⟩
    rw [hpNodesSz, show p.nodes.size + (nid - p.nodes.size) = nid by omega] at hpsz hgetAll?
    rw [Array.getElem_toList] at hvn
    simp only [DagView.nodeRec?, hlt, hltX, ↓reduceDIte, Option.some.injEq] at hnr; subst hnr
    have hgetAll : aNd[nid]'(by omega) = info := Option.some.inj ((Array.getElem?_eq_getElem
      (by omega)).symm.trans hgetAll?)
    refine ⟨aSr, aSy, p.syms ++ c.symsX, pref, info, hpsz, fun cid hc => ?_,
      by rw [← hgetAll, (hnodeP nid (by omega)).2.1],
      by simpa [DagView.poolForNode, DagView.litsForNode, hlt] using hvn⟩
    rw [← arrayPrefix_getElem hpfxAll (by omega), (hnodeP cid (by omega)).2.1]
private theorem allEqSort_mem {s0 : SmtSort} :
    ∀ {ss : List SmtSort}, allEqSort s0 ss = true → ∀ s ∈ ss, s = s0
  | [], _, _, hm => nomatch hm
  | _ :: rest, h, _, hm => by
    simp only [allEqSort, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hm with rfl | htail
    · exact h.1
    · exact allEqSort_mem h.2 _ htail
private theorem dag_arith_typ
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let d : DagView := ⟨p, c⟩
    (nr.ar = .literal → ((nr.op = NodeOp.intPos.toUInt16 ∨ nr.op = NodeOp.intNeg.toUInt16) →
      d.nodeSortExt nid = .int) ∧ (nr.op = NodeOp.realLit.toUInt16 → d.nodeSortExt nid = .real)) ∧
    (nr.ar = .inline1 → (nr.op = NodeOp.toReal.toUInt16 → d.nodeSortExt nid = .real ∧ d.nodeSortExt
      nr.a0.toNat = .int) ∧ (nr.op = NodeOp.intNegOp.toUInt16 → d.nodeSortExt nr.a0.toNat = .int) ∧
      (nr.op = NodeOp.realNegOp.toUInt16 → d.nodeSortExt nr.a0.toNat = .real)) ∧
    (nr.ar = .inline2 → ((nr.op = NodeOp.intAdd.toUInt16 ∨ nr.op = NodeOp.intSub.toUInt16 ∨ nr.op =
      NodeOp.intMul.toUInt16) → d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat =
      .int) ∧ ((nr.op = NodeOp.realAdd.toUInt16 ∨ nr.op = NodeOp.realSub.toUInt16 ∨ nr.op =
      NodeOp.realMul.toUInt16) → d.nodeSortExt nr.a0.toNat = .real ∧ d.nodeSortExt nr.a1.toNat =
      .real)) ∧
    (nr.ar = .pooled →
      (nr.op = NodeOp.intAdd.toUInt16 → ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode nid)[nr.a0.toNat +
        j]? = some ck → d.nodeSortExt ck.toNat = .int) ∧
      (nr.op = NodeOp.realAdd.toUInt16 →
        ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode nid)[nr.a0.toNat + j]? = some ck →
          d.nodeSortExt ck.toNat = .real)) := by
  dsimp only
  rcases dag_node_val hctx hnid hnr with ⟨sorts, syms, syR, pref, info, hpsz, hpS, hiS, hvnM⟩
  have hb_nd : (nr.ar = .literal ∨ nr.ar = .inline1 ∨ (nr.ar = .inline2 ∧ nr.op ≠
    NodeOp.dtTester.toUInt16) ∨ (nr.ar = .pooled ∧ nr.op ≠ NodeOp.dtUpdater.toUInt16)) →
    validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode nid) ((⟨p, c⟩ : DagView).litsForNode nid)
    sorts syms pref nr = some info := by
    intro hnd; cases wfMode with
    | qfBasic => exact hvnM
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvnM
      by_cases hS : nr.sortId.toNat < sorts.size
      · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind] at hvnM
        cases hop : NodeOp.ofUInt16? nr.op with
        | none => simp [hop] at hvnM
        | some op =>
          have hopC := toUInt16_of_nodeOpOfUInt16? hop; simp only [hop] at hvnM
          rcases hnd with har | har | ⟨har, hne⟩ | ⟨har, hne⟩
          · simpa only [har] using hvnM
          · simpa only [har] using hvnM
          · simp only [har] at hvnM; have hneB : (op == .dtTester) = false := by
              cases op <;> first | exact (hne hopC.symm).elim | rfl
            simpa only [hneB, Bool.false_eq_true, ↓reduceIte] using hvnM
          · simp only [har] at hvnM; have hneB : (op == .dtUpdater) = false := by
              cases op <;> first | exact (hne hopC.symm).elim | rfl
            simpa only [hneB, Bool.false_eq_true, ↓reduceIte] using hvnM
      · simp [hS] at hvnM
  refine ⟨fun har => ?_, fun har => ?_, fun har => ?_, fun har => ?_⟩
  · have hv := hb_nd (Or.inl har); unfold validateNodeRec? at hv
    by_cases hS : nr.sortId.toNat < sorts.size
    · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, har] at hv
      have hlitS : ∀ {op : NodeOp} {s : SmtSort}, nr.op = op.toUInt16 →
          (match op with
           | .intPos | .intNeg => s = .int
           | .realLit => s = .real
           | _ => False) → (⟨p, c⟩ : DagView).nodeSortExt nid = s := by
        intro op s ho hs
        rw [ho, show NodeOp.ofUInt16? _ = _ from NodeOp.ofUInt16?_toUInt16 _] at hv
        dsimp only at hv; split at hv
        · contradiction
        · cases hex : extractLitLimbs? ((⟨p, c⟩ : DagView).litsForNode nid)
              nr.a0.toNat nr.a1.toNat with
          | none => simp [hex] at hv
          | some _ =>
            simp only [hex] at hv
            cases op <;> simp at hs <;> subst hs <;> (
              dsimp only at hv; repeat (split at hv <;> try contradiction)
              cases Option.some.inj hv; exact hiS.symm)
      exact ⟨fun ho => ho.elim (fun h => hlitS h rfl) (fun h => hlitS h rfl), fun h => hlitS h rfl⟩
    · simp [hS] at hv
  · have hv := hb_nd (Or.inr (Or.inl har))
    have ha0Lt : nr.a0.toNat < nid := ((nodeRec_bounds_of_rawDagCtx hctx hnid
      hnr).2.2.2.2.2.2.2.2.2.2.2.1 har).1
    have ha0P : nr.a0.toNat < pref.size := by omega
    unfold validateNodeRec? at hv
    by_cases hS : nr.sortId.toNat < sorts.size
    · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, har] at hv
      refine ⟨fun ho => ?_, fun ho => ?_, fun ho => ?_⟩ <;> (
        rw [ho, show NodeOp.ofUInt16? _ = _ from NodeOp.ofUInt16?_toUInt16 _] at hv
        dsimp only at hv
        split at hv <;> first | contradiction |
          (split at hv <;> first | contradiction |
            (rename_i hchk; cases Option.some.inj hv; unfold checkOpTypingB at hchk
             simp only [List.map_cons, List.map_nil, ha0P, ↓reduceDIte, Bool.and_eq_true,
               beq_iff_eq, List.cons.injEq, and_true] at hchk
             rw [hpS nr.a0.toNat ha0P] at hchk
             first | exact ⟨by rw [← hiS, hchk.2], hchk.1⟩ | exact hchk.1)))
    · simp [hS] at hv
  · have hchk2 : ∀ {op : NodeOp}, nr.op = op.toUInt16 → op ≠ .dtTester → nr.a0.toNat < nid ∧
      nr.a1.toNat < nid ∧ checkOpTypingB pref op [nr.a0.toNat, nr.a1.toNat] info.sort = true := by
      intro op ho hneT; have hneU : nr.op ≠ NodeOp.dtTester.toUInt16 := by
        rw [ho]; intro h; apply hneT; have h1 := congrArg NodeOp.ofUInt16? h
        rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1; exact Option.some.inj h1
      have hv := hb_nd (Or.inr (Or.inr (Or.inl ⟨har, hneU⟩)))
      rcases (nodeRec_bounds_of_rawDagCtx hctx hnid hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 har with ⟨hbad,
        _⟩ | ⟨_, h1, h2⟩
      · exact absurd hbad hneU
      · unfold validateNodeRec? at hv
        split at hv <;> first | contradiction |
          (simp only [Bind.bind, Option.bind, har, ho, NodeOp.ofUInt16?_toUInt16] at hv
           split at hv <;> first | contradiction | (split at hv <;> first | contradiction |
             (rename_i hchk; cases Option.some.inj hv; exact ⟨h1, h2, hchk⟩)))
    have hbinS : ∀ {op : NodeOp} {s : SmtSort}, nr.op = op.toUInt16 →
        (match op with
         | .intAdd | .intSub | .intMul => s = .int
         | .realAdd | .realSub | .realMul => s = .real
         | _ => False) →
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = s ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = s := by
      intro op s ho hs; have hneT : op ≠ .dtTester := by rintro rfl; exact hs
      rcases hchk2 ho hneT with ⟨_, _, hchk⟩
      have h0P : nr.a0.toNat < pref.size := by omega
      have h1P : nr.a1.toNat < pref.size := by omega
      cases op <;> simp at hs <;> subst hs <;> (
        unfold checkOpTypingB at hchk
        simp only [List.map_cons, List.map_nil, h0P, h1P, ↓reduceDIte, allEqSort, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hchk
        rw [hpS nr.a0.toNat h0P, hpS nr.a1.toNat h1P] at hchk
        first | exact ⟨hchk.1.2.1, hchk.1.2.2⟩ | exact ⟨hchk.1.1, hchk.1.2⟩)
    exact ⟨fun ho => ho.elim (fun h => hbinS h rfl) (fun h => h.elim (fun h => hbinS h rfl) (fun h
      => hbinS h rfl)), fun ho => ho.elim (fun h => hbinS h rfl) (fun h => h.elim (fun h => hbinS h
      rfl) (fun h => hbinS h rfl))⟩
  · have hexMem : ∀ (pool : Array UInt32) (cnt off : Nat) {cs : List Nat}, extractPoolChildren?
      pool pref.size off cnt = some cs → ∀ j < cnt, ∀ ck, pool[off + j]? = some ck → ck.toNat ∈ cs
      ∧ ck.toNat < nid := by
      intro pool cnt; induction cnt with
      | zero => intro _ _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
      | succ k ih =>
        intro off cs hex j hj ck hget; unfold extractPoolChildren? at hex
        by_cases hOff : off < pool.size
        · simp only [hOff, ↓reduceDIte] at hex
          by_cases hBnd : pool[off].toNat < pref.size
          · simp only [hBnd, ↓reduceIte] at hex
            cases hrec : extractPoolChildren? pool pref.size (off + 1) k with
            | none => simp [hrec] at hex
            | some rest =>
              simp only [hrec, Option.some.injEq] at hex; subst hex
              cases j with
              | zero =>
                rw [Nat.add_zero, Array.getElem?_eq_getElem hOff, Option.some.injEq] at hget
                subst hget; exact ⟨List.mem_cons_self .., by omega⟩
              | succ j' =>
                rw [show off + (j' + 1) = (off + 1) + j' by omega] at hget
                rcases ih (off + 1) hrec j' (Nat.lt_of_succ_lt_succ hj) ck hget with ⟨hm, hlt⟩
                exact ⟨List.mem_cons_of_mem _ hm, hlt⟩
          · simp [hBnd] at hex
        · simp [hOff] at hex
    have hpoolOp : ∀ (op : NodeOp) (sWant : SmtSort), nr.op = op.toUInt16 → op ≠ .dtUpdater → (op =
      .intAdd ∧ sWant = .int ∨ op = .realAdd ∧ sWant = .real) → ∀ j < nr.a1.toNat, ∀ ck, ((⟨p, c⟩ :
      DagView).poolForNode nid)[nr.a0.toNat + j]? = some ck → (⟨p, c⟩ : DagView).nodeSortExt
      ck.toNat = sWant := by
      intro op sWant ho hneU hkind j hj ck hget
      have hneOp : nr.op ≠ NodeOp.dtUpdater.toUInt16 := by
        rw [ho]; intro h; apply hneU; have h1 := congrArg NodeOp.ofUInt16? h
        rw [NodeOp.ofUInt16?_toUInt16, NodeOp.ofUInt16?_toUInt16] at h1; exact Option.some.inj h1
      have hv := hb_nd (Or.inr (Or.inr (Or.inr ⟨har, hneOp⟩))); unfold validateNodeRec? at hv
      by_cases hS : nr.sortId.toNat < sorts.size
      · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, har, ho,
          NodeOp.ofUInt16?_toUInt16] at hv
        cases hbad : (isNonOpNodeTag op || !decide (if isBinderNodeOp op = true then nr.a1.toNat ≥
          2 else nr.a1.toNat ≥ 3) || decide (nr.a0.toNat + nr.a1.toNat > ((⟨p, c⟩ :
          DagView).poolForNode nid).size))
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hv
          cases hex : extractPoolChildren? ((⟨p, c⟩ : DagView).poolForNode nid)
              pref.size nr.a0.toNat nr.a1.toNat with
          | none => simp [hex] at hv
          | some cs =>
            simp only [hex] at hv
            by_cases hchk : checkOpTypingB pref op cs sorts[nr.sortId.toNat] = true
            · rcases hexMem _ _ _ hex j hj ck hget with ⟨hm, hltC⟩
              have hcP : ck.toNat < pref.size := by omega
              have hsMem : (if h : ck.toNat < pref.size then pref[ck.toNat].sort else .bool) ∈
                  cs.map (fun c => if h : c < pref.size then pref[c].sort else .bool) :=
                List.mem_map.mpr ⟨ck.toNat, hm, rfl⟩
              rcases hkind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
                unfold checkOpTypingB at hchk; simp only [Bool.and_eq_true] at hchk
                have hsEq := allEqSort_mem hchk.1.2 _ hsMem
                simpa only [hcP, ↓reduceDIte, hpS ck.toNat hcP] using hsEq)
            · simp [hchk] at hv
        · simp only [hbad, ↓reduceIte] at hv; cases hv
      · simp [hS] at hv
    exact ⟨fun ho => hpoolOp .intAdd .int ho (by decide) (Or.inl ⟨rfl, rfl⟩), fun ho => hpoolOp
      .realAdd .real ho (by decide) (Or.inr ⟨rfl, rfl⟩)⟩
private theorem extractLitLimbs?_one_getD {lits : Array UInt64} {a0 : Nat} (h : a0 < lits.size) :
    extractLitLimbs? lits a0 1 = some [lits.getD a0 0] := by simp [extractLitLimbs?, h, Array.getD]
private theorem extractLitLimbs?_three_getD {lits : Array UInt64} {a0 : Nat} (h : a0 + 3 ≤
    lits.size) : extractLitLimbs? lits a0 3 = some [lits.getD a0 0, lits.getD (a0 + 1) 0, lits.getD
    (a0 + 2) 0] := by
  have h0 : a0 < lits.size := by omega
  have h1 : a0 + 1 < lits.size := by omega
  have h2 : a0 + 2 < lits.size := by omega
  simp [extractLitLimbs?, Array.getD, h0, h1, h2]
private theorem limbsToRat?_three_ofInt {R : Type} [RealField R] {hdr mag den : UInt64} (hhdr : hdr
    = 2 ∨ hdr = 3) (hmP : 0 < mag.toNat) (hden : den = 1) : ∃ q : Rat, limbsToRat? [hdr, mag, den]
    = some q ∧ RealField.ofRat (R := R) q = RealField.ofInt (if hdr = 2 then (mag.toNat : Int) else
    -(mag.toNat : Int)) := by
  subst hden; have hmagNe0 : (mag != 0) = true := bne_iff_ne.mpr
    (fun hz => by rw [hz] at hmP; exact Nat.lt_irrefl 0 hmP)
  have hne : mag.toNat ≠ 0 := by omega
  refine ⟨mkRat (if hdr = 2 then (mag.toNat : Int) else -(mag.toNat : Int)) 1, ?_, ?_⟩
  · rcases hhdr with rfl | rfl <;> (
      unfold limbsToRat?
      change (if ([1].isEmpty || !nonZeroTopLimbB [mag] || !nonZeroTopLimbB [1]) = true then none
        else _) = _
      simp [nonZeroTopLimbB, hmagNe0, limbsToNat, hne, Nat.gcd_one_right, show ((3 : UInt64) = 2) ↔
        False by decide])
  · rw [RealField.ofRat_mkRat _ (by decide), RealField.fromNat_one,
      Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one, Lean.Grind.Semiring.mul_one]
private theorem wp_lit_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hLitBase : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec) {aIn0 aCert : Arg Val i64} {aNid :
    Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hdag : RawDagFramed true aIn0.val in0 aCert.val cert) (hm : (bytes aIn0.val in0 ⋆ bytes
    aCert.val cert ⋆ R) m) (hk : wp Γ Q X (k (if aNid.val.toNat < (probHdrAt
    in0).toWire.nNodes.toNat then aIn0.val + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
    else aCert.val + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff, ())) m) : wp Γ Q X
    (Expr.call (as := [i64, i64, i32]) "cpc_node_lit_base" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; exact hLitBase _ m _ X ⟨in0, cert, R, hdag, hm, hk⟩
private theorem wp_lit_bnd {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hLitBnd
    : Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec) {aIn0 aCert : Arg Val i64} {aNid : Arg Val
    i32} {k : Tup Val [i32] → Expr Val Cont rs} {in0 cert : List UInt8} {R : Mem 64 → Prop} (hdag :
    RawDagFramed true aIn0.val in0 aCert.val cert) (hm : (bytes aIn0.val in0 ⋆ bytes aCert.val cert
    ⋆ R) m) (hk : wp Γ Q X (k (if aNid.val.toNat < (probHdrAt in0).toWire.nNodes.toNat then
    (probHdrAt in0).toWire.nLit.toBitVec else (certHdrAt cert).toWire.nLitX.toBitVec, ())) m) : wp
    Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_lit_bound" (aIn0, aCert, aNid, ()) k) m
    := by
  apply wp_call_of_spec; dsimp only [vals]; exact hLitBnd _ m _ X ⟨in0, cert, R, hdag, hm, hk⟩
private theorem rawDagCtx_bounds (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) :
    (⟨p, c⟩ : DagView).nNodes < noneId.toNat ∧ pC.toNat + cert.length < 2 ^ 64 ∧ rawNodeBound true
    in0 cert = (⟨p, c⟩ : DagView).nNodes ∧ aNd.size = (⟨p, c⟩ : DagView).nNodes ∧ (∀ nid (_ : nid <
    aNd.size), (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧ aNd[nid].sort
    = (⟨p, c⟩ : DagView).nodeSortExt nid ∧ SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid)
    (rawNodeSpack in0 cert nid)) := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpH, hcH, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haSz, _, hnp⟩
  have h1 := hctx.1.2.2; simp only [↓reduceIte] at h1
  refine ⟨by dsimp only [DagView.nNodes]; rw [hnP, hnC, hpH, hcH]; exact h1.2.2.2.2, h1.2.1,
    by unfold rawNodeBound; dsimp only [DagView.nNodes]
       simp only [↓reduceIte, ← hpH, ← hcH, hnP, hnC], haSz, hnp⟩
private theorem wp_lit_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hRd64 :
    Γ.Has "cpc_rd_u64" cpcRdU64Spec) {R : Mem 64 → Prop} {nid : Nat} {aBase aIdx : Arg Val i64} {k
    : Tup Val [i64] → Expr Val Cont rs} (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy
    aNd) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m) (hbase : aBase.val = if nid < (probHdrAt
    in0).toWire.nNodes.toNat then p0 + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff else pC
    + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) (hidx : aIdx.val.toNat < ((⟨p, c⟩ :
    DagView).litsForNode nid).size) (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).litsForNode nid).getD
    aIdx.val.toNat 0).toBitVec, ())) m) : wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u64"
    (aBase, aIdx, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  apply wp_call_of_spec; dsimp only [vals]
  by_cases hlt : nid < p.nodes.size
  · have hltH : nid < (probHdrAt in0).toWire.nNodes.toNat := by rwa [← hpHdr, ← hnP]
    simp only [DagView.litsForNode, hlt, ↓reduceIte] at hidx hk
    rcases prob_lit_eq_u64AtByteOff hctx.2.1 hidx with ⟨hbnd, hlitEq⟩
    refine hRd64 _ m _ X ⟨p0, in0, p.header.layout.litOff, bytes pC cert ⋆ R,
      by rw [hbase]; simp [hltH, hpHdr], hctx.1.2.1, by omega, by framecalc using hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hlitEq] at
      hk
  · have hltH : ¬ nid < (probHdrAt in0).toWire.nNodes.toNat := by rwa [← hpHdr, ← hnP]
    simp only [DagView.litsForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_litX_eq_u64AtByteOff hctx.2.2.1 hidx with ⟨hbnd, hlitEq⟩
    refine hRd64 _ m _ X ⟨pC, cert, c.header.layout.litXOff, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp [hltH, hcHdr], (rawDagCtx_bounds hctx).2.1, by omega,
      by framecalc using hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hlitEq] at
      hk
private theorem raw_opar_nat
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    {nid : Nat} {nr : NodeRec} (hnid : nid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    let raw := rawNodeRec in0 cert nid; raw.a0 = nr.a0.toBitVec ∧ raw.a1 = nr.a1.toBitVec ∧
    (raw.op_ar &&& 0xFFFF#32).toNat = nr.op.toNat ∧
    (raw.op_ar >>> 16).toNat = nr.ar.toUInt16.toNat := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hnid hnr
  refine ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hb.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.op.toNat_lt (by decide))
  · rw [hb.2.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans nr.ar.toUInt16.toNat_lt (by decide))

end DagHelpers
theorem cpc_lin_read_const_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hLitBase :
    Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec) (hLitBnd : Γ.Has "cpc_node_lit_bound"
    cpcNodeLitBoundSpec) (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) : ∀ xs m Q X,
    cpcLinReadConstSpec xs m Q X → Func.wp Γ cpc_lin_read_const_body xs m Q X := by
  rintro ⟨p0, pC, tid, aS, ⟨⟩⟩ m Q X ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, _,
    hm, hQ⟩
  let d : DagView := ⟨p, c⟩; have hret0 : Q (0#64, ()) m := hQ 0#64 (fun h => absurd h (by decide))
  rcases rawDagCtx_bounds hctx with ⟨_, _, hnbEq, _, _⟩
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1; have htidD : tid.toNat < d.nNodes := htL
  obtain ⟨nr0, hnr0⟩ := dagView_nodeRec?_of_lt htidD
  have hb0 := nodeRec_bounds_of_rawDagCtx hctx htidD hnr0
  have ht0 := dag_arith_typ hctx htidD hnr0; unfold Func.wp cpc_lin_read_const_body
  refine wp_naddr hAddr hdag hm rfl rfl (by dsimp only [Arg.val]; rw [hnbEq]; exact htidD) ?_
  refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) (congrArg (_ + ·)
    rfl) ?_
  c0_hstraight
  refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) (congrArg (_ + ·)
    rfl) ?_
  c0_hstraight
  refine wp_join_grp_mem (fun (curBv, nrAddr, opBv, arBv, ()) => ∃ (cur : Nat) (nr : NodeRec),
    curBv.toNat = cur ∧ cur < d.nNodes ∧ d.nodeRec? cur = some nr ∧ nrAddr = rawNodeAddr p0 pC in0
    cert cur ∧ opBv.toNat = nr.op.toNat ∧ arBv.toNat = nr.ar.toUInt16.toNat ∧ ((cur = tid.toNat) ∨
    (aS ≠ 0#64 ∧ d.nodeSortExt tid.toNat = .real ∧ nr0.ar = .inline1 ∧ nr0.op =
    NodeOp.toReal.toUInt16 ∧ cur = nr0.a0.toNat))) (fun ⟨curBv, nrAddr, opBv, arBv, ⟨⟩⟩ ⟨cur, nr,
    hcurBv, hcL, hnr, haddrEq, hopBv, harBv, hcC⟩ => ?_) (fun Jtr hJtr => ?_)
  · have hb := nodeRec_bounds_of_rawDagCtx hctx hcL hnr; have ht := dag_arith_typ hctx hcL hnr
    c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun har4B => ?_)
    have harLit : nr.ar = .literal := (arityCode_of_toUInt16_toNat
      (by rw [← harBv, bne_eq_false_iff_eq.mp har4B]; rfl)).2.2.2.2.1 rfl
    c0_hstraight; refine wp_lit_base hLitBase hdag hm ?_
    refine wp_lit_bnd hLitBnd hdag hm ?_
    refine wp_load_nr_a0 hdag hm (nid := cur) (by rw [hnbEq]; exact hcL) haddrEq ?_
    c0_hstraight; refine wp_load_nr_a1 hdag hm (nid := cur) (by rw [hnbEq]; exact hcL)
      (by dsimp only [Arg.val]; rw [haddrEq]; rfl) ?_
    c0_hstraight; let rawC := rawNodeRec in0 cert cur
    have hlitBnd : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode cur).size :=
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harLit
    have ha0C : rawC.a0 = nr.a0.toBitVec := hb.2.2.2.2.1
    have ha1C : rawC.a1 = nr.a1.toBitVec := hb.2.2.2.2.2.1
    have ha0W : (BitVec.setWidth 64 rawC.a0).toNat = nr.a0.toNat := by rw [ha0C, zext32_toNat]; rfl
    have hlbE : (if curBv.toNat < (probHdrAt in0).toWire.nNodes.toNat then
          p0 + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
        else pC + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) =
        (if cur < (probHdrAt in0).toWire.nNodes.toNat then p0 + BitVec.ofNat 64 (probHdrAt
          in0).toWire.layout.litOff
        else pC + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) := by rw [hcurBv]
    have hfinI : ∀ (r : BitVec 64) (cv : Int), (r >>> 1#64).toNat < 0x20000000000000 → ((r >>>
      1#64).toNat : Int) - 0x10000000000000 = cv → -0x10000000000000 < cv → cv < 0x10000000000000 →
      d.nodeSortExt cur = .int → (∀ ival, IsIntHom d ival → ival cur = cv) → Q (r, ()) m := by
      intro r cv hsh hcvEq hlo hhi hsortI hvalI
      have hsh1 : (r >>> 1).toNat = (r >>> 1#64).toNat := rfl
      apply hQ r; intro _; dsimp; rw [hsh1, hcvEq]; refine ⟨hlo, hhi, hsh, ?_⟩
      rcases hcC with rfl | ⟨hasNe, htidR, har0, hop0, hcurA0⟩
      · by_cases has0 : aS = 0#64 <;> simp only [has0, ↓reduceIte]
        · exact ⟨hsortI, hvalI⟩
        · exact Or.inl ⟨hsortI, hvalI⟩
      · simp only [hasNe, ↓reduceIte]; refine Or.inr ⟨htidR, fun R _ ival rval hrh => ?_⟩
        rw [(hrh.2.2 tid.toNat htidD nr0 hnr0).1 har0 hop0, ← hcurA0, hvalI ival hrh.1]
    have hfinR : ∀ (r : BitVec 64) (cv : Int), aS ≠ 0#64 → (r >>> 1#64).toNat < 0x20000000000000 →
      ((r >>> 1#64).toNat : Int) - 0x10000000000000 = cv → -0x10000000000000 < cv → cv <
      0x10000000000000 → d.nodeSortExt cur = .real → (∀ (R : Type) [RealField R] (ival : Nat → Int)
      (rval : Nat → R), IsRealHom d ival rval → rval cur = RealField.ofInt cv) → Q (r, ()) m := by
      intro r cv hasNe hsh hcvEq hlo hhi hsortR hvalR
      have hsh1 : (r >>> 1).toNat = (r >>> 1#64).toNat := rfl; apply hQ r; intro _; dsimp; rw
        [hsh1, hcvEq]; refine ⟨hlo, hhi, hsh, ?_⟩; simp only [hasNe, ↓reduceIte]
      rcases hcC with rfl | ⟨_, _, har0, hop0, hcurA0⟩
      · exact Or.inr ⟨hsortR, hvalR⟩
      · have hcurI : d.nodeSortExt cur = .int := by rw [hcurA0]; exact ((ht0.2.1 har0).1 hop0).2
        rw [hcurI] at hsortR; cases hsortR
    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ1 => ?_)
    · refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ2 => ?_)
      · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hasNeB => ?_)
        have hasNe : aS ≠ 0#64 := of_decide_eq_false hasNeB
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ3 => ?_)
        · c0_hstraight; refine wp_jnz_split' (fun hopRB => ?_) (fun _ => hret0)
          c0_hstraight; refine wp_jnz_split' (fun ha1_3B => ?_) (fun _ => hret0)
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hret0)
          have hopR : nr.op = NodeOp.realLit.toUInt16 := UInt16.toNat_inj.mp
            (by rw [← hopBv, of_decide_eq_true hopRB]; rfl)
          have ha1_3 : nr.a1.toNat = 3 := by
            have h1 : rawC.a1 = 3#32 := of_decide_eq_true ha1_3B
            rw [ha1C] at h1; exact congrArg BitVec.toNat h1
          have ha0Lt32 : nr.a0.toNat < 2 ^ 32 := nr.a0.toBitVec.isLt
          have ha0W1 : (BitVec.setWidth 64 rawC.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 := by
            change (BitVec.setWidth 64 rawC.a0 + 1#64).toNat = _
            rw [BitVec.toNat_add, ha0W, show (1#64).toNat = 1 from rfl]; omega
          have ha0W2 : (BitVec.setWidth 64 rawC.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 := by
            change (BitVec.setWidth 64 rawC.a0 + 2#64).toNat = _
            rw [BitVec.toNat_add, ha0W, show (2#64).toNat = 2 from rfl]; omega
          c0_hstraight; refine wp_lit_u64 (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; change _ < (d.litsForNode cur).size; rw [ha0W]; omega) ?_
          c0_hstraight; refine wp_lit_u64 (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; change _ < (d.litsForNode cur).size; rw [ha0W1]; omega) ?_
          c0_hstraight; refine wp_lit_u64 (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; change _ < (d.litsForNode cur).size; rw [ha0W2]; omega) ?_
          c0_hstraight; let lits := d.litsForNode cur
          let hdrU := lits.getD nr.a0.toNat 0; let magU := lits.getD (nr.a0.toNat + 1) 0
          let denU := lits.getD (nr.a0.toNat + 2) 0
          have hex3 : extractLitLimbs? lits nr.a0.toNat nr.a1.toNat = some [hdrU, magU, denU] := by
            rw [ha1_3]; exact extractLitLimbs?_three_getD (by rw [← ha1_3]; exact hlitBnd)
          refine wp_join_grp_mem (fun _ => hdrU.toBitVec = 2#64 ∨ hdrU.toBitVec = 3#64) (fun _
            hhdr23 => ?_) (fun _ hJh => ?_)
          · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagNe0B => ?_)
            c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagLtB => ?_)
            c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hden1B => ?_)
            have hmP : 0 < magU.toNat := by
              dsimp only [Arg.val] at hmagNe0B; change (_ == 0#64) = false at hmagNe0B
              rw [ha0W1] at hmagNe0B
              exact Nat.pos_of_ne_zero fun hz => (of_decide_eq_false hmagNe0B)
                (BitVec.eq_of_toNat_eq hz)
            have hmLt : magU.toNat < 0x10000000000000 := by
              dsimp only [Arg.val] at hmagLtB
              change BitVec.ule 0x10000000000000#64 _ = false at hmagLtB
              rw [ha0W1, BitVec.ule, decide_eq_false_iff_not] at hmagLtB
              exact Nat.lt_of_not_le hmagLtB
            have hden1 : denU = 1 := by
              dsimp only [Arg.val] at hden1B; change (_ != 1#64) = false at hden1B
              rw [ha0W2] at hden1B; exact UInt64.eq_of_toBitVec_eq (bne_eq_false_iff_eq.mp hden1B)
            have hhdrU : hdrU = 2 ∨ hdrU = 3 := hhdr23.elim (Or.inl ∘ UInt64.eq_of_toBitVec_eq)
              (Or.inr ∘ UInt64.eq_of_toBitVec_eq)
            c0_hstraight; refine wp_join_grp_mem
              (fun (retBv, ()) =>
                let cv : Int := if hdrU = 2 then (magU.toNat : Int) else -(magU.toNat : Int)
                (retBv >>> 1#64).toNat < 0x20000000000000 ∧
                ((retBv >>> 1#64).toNat : Int) - 0x10000000000000 = cv ∧
                -0x10000000000000 < cv ∧ cv < 0x10000000000000)
              (fun ⟨retBv, ⟨⟩⟩ ⟨hsh, hcvEq, hlo, hhi⟩ => ?_) (fun _ hJr => ?_)
            · c0_hfast_nobound
              refine hfinR retBv _ hasNe hsh hcvEq hlo hhi ((ht.1 harLit).2 hopR) fun R _ ival rval
                hrh => ?_
              rcases limbsToRat?_three_ofInt (R := R) hhdrU hmP hden1 with ⟨q, hqDec, hqVal⟩
              rw [hrh.2.1 cur hcL nr [hdrU, magU, denU] q hnr harLit hopR hex3 hqDec, hqVal]
            · refine wp_jnz_split' (fun hh2B => ?_) (fun hh3B => ?_)
              · dsimp only [Arg.val] at hh2B; change (_ == 2#64) = true at hh2B; rw [ha0W] at hh2B
                have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq (of_decide_eq_true hh2B)
                c0_hstraight; apply hJr; simp only [hh2, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W1]; exact lp_pos hmLt
              · dsimp only [Arg.val] at hh3B; change (_ == 2#64) = false at hh3B; rw [ha0W] at hh3B
                have hhNe2 : hdrU ≠ 2 := fun h2 => (of_decide_eq_false hh3B) (congrArg
                  UInt64.toBitVec h2)
                c0_hstraight; apply hJr; simp only [hhNe2, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W1]; exact lp_neg hmP hmLt
          · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun heq2B => ?_)
            · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun heq3B => ?_)
              dsimp only [Arg.val] at heq3B; change (_ != 3#64) = false at heq3B; rw [ha0W] at heq3B
              c0_hstraight; exact hJh () (Or.inr (bne_eq_false_iff_eq.mp heq3B))
            · dsimp only [Arg.val] at heq2B; change (_ != 2#64) = false at heq2B; rw [ha0W] at heq2B
              c0_hstraight; exact hJh () (Or.inl (bne_eq_false_iff_eq.mp heq2B))
        · c0_hstraight; refine wp_jnz_split' (fun hopRB => ?_) (fun _ => hJ3 () trivial)
          c0_hstraight; refine wp_jnz_split' (fun ha1ZB => ?_) (fun _ => hJ3 () trivial)
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hJ3 () trivial)
          c0_hfast_nobound
          have hopR : nr.op = NodeOp.realLit.toUInt16 := UInt16.toNat_inj.mp
            (by rw [← hopBv, of_decide_eq_true hopRB]; rfl)
          have ha1Z : nr.a1.toNat = 0 := by
            have h1 : rawC.a1 = 0#32 := of_decide_eq_true ha1ZB
            rw [ha1C] at h1; exact congrArg BitVec.toNat h1
          have hex0 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat = some [] := by
            rw [ha1Z]; rfl
          refine hfinR (1#64 ||| (0x10000000000000#64 <<< 1#64)) 0 hasNe (by decide) (by decide)
            (by decide) (by decide) ((ht.1 harLit).2 hopR) fun R _ ival rval hrh => ?_
          rw [hrh.2.1 cur hcL nr [] 0 hnr harLit hopR hex0 rfl, RealField.ofRat_zero,
            RealField.ofInt_zero]
      · refine wp_join_grp_mem (fun _ => opBv = 0x0004#32 ∨ opBv = 0x0005#32) (fun _ hop45 => ?_)
          (fun _ hJop => ?_)
        · c0_hstraight; refine wp_jnz_split' (fun ha1_1B => ?_) (fun _ => hJ2 () trivial)
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hJ2 () trivial)
          have ha1_1 : nr.a1.toNat = 1 := by
            have h1 : rawC.a1 = 1#32 := of_decide_eq_true ha1_1B
            rw [ha1C] at h1; exact congrArg BitVec.toNat h1
          have ha0Lt : nr.a0.toNat < (d.litsForNode cur).size := by omega
          c0_hstraight; refine wp_lit_u64 (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; rw [ha0W]; exact ha0Lt) ?_
          let magU := (d.litsForNode cur).getD nr.a0.toNat 0
          have hex1 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat =
              some [magU] := by rw [ha1_1]; exact extractLitLimbs?_one_getD ha0Lt
          refine wp_join_grp_mem (fun _ => opBv = 0x0005#32 → 0 < magU.toNat) (fun _ hnegPos => ?_)
            (fun _ hJnz => ?_)
          · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagLtB => ?_)
            have hmLt : magU.toNat < 0x10000000000000 := by
              dsimp only [Arg.val] at hmagLtB
              change BitVec.ule 0x10000000000000#64 _ = false at hmagLtB
              rw [ha0W, BitVec.ule, decide_eq_false_iff_not] at hmagLtB
              exact Nat.lt_of_not_le hmagLtB
            c0_hstraight; refine wp_join_grp_mem
              (fun (retBv, ()) =>
                let cv : Int := if opBv = 0x0004#32 then (magU.toNat : Int) else -(magU.toNat : Int)
                (retBv >>> 1#64).toNat < 0x20000000000000 ∧
                ((retBv >>> 1#64).toNat : Int) - 0x10000000000000 = cv ∧
                -0x10000000000000 < cv ∧ cv < 0x10000000000000)
              (fun ⟨retBv, ⟨⟩⟩ ⟨hsh, hcvEq, hlo, hhi⟩ => ?_) (fun _ hJr => ?_)
            · c0_hfast_nobound
              have hopIN : nr.op = NodeOp.intPos.toUInt16 ∨ nr.op = NodeOp.intNeg.toUInt16 :=
                hop45.elim (fun h4 => Or.inl (UInt16.toNat_inj.mp (by rw [← hopBv, h4]; rfl))) (fun
                h5 => Or.inr (UInt16.toNat_inj.mp (by rw [← hopBv, h5]; rfl)))
              refine hfinI retBv _ hsh hcvEq hlo hhi ((ht.1 harLit).1 hopIN) fun ival hih => ?_
              have hlitHom := hih.1 cur hcL nr [magU] hnr harLit hex1
              have hlimbs : limbsToNat [magU] = magU.toNat := by simp [limbsToNat]
              rcases hop45 with h4 | h5
              · simp only [h4, ↓reduceIte]
                rw [hlitHom.1 (UInt16.toNat_inj.mp (by rw [← hopBv, h4]; rfl)), hlimbs]
              · simp only [show opBv ≠ 0x0004#32 by rw [h5]; decide, ↓reduceIte]
                rw [hlitHom.2 (UInt16.toNat_inj.mp (by rw [← hopBv, h5]; rfl)), hlimbs]
            · refine wp_jnz_split' (fun h4B => ?_) (fun h5B => ?_)
              · have h4 : opBv = 0x0004#32 := of_decide_eq_true h4B; c0_hstraight; apply hJr; simp
                  only [h4, ↓reduceIte]; dsimp only [Arg.val]; rw [ha0W]; exact lp_pos hmLt
              · have hne4 : opBv ≠ 0x0004#32 := of_decide_eq_false h5B; c0_hstraight; apply hJr;
                  simp only [hne4, ↓reduceIte]; dsimp only [Arg.val]; rw [ha0W]
                exact lp_neg (hnegPos (hop45.resolve_left hne4)) hmLt
          · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hne5B => ?_)
            · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hnzB => ?_)
              dsimp only [Arg.val] at hnzB; change (_ == 0#64) = false at hnzB; rw [ha0W] at hnzB
              c0_hstraight
              exact hJnz () fun _ => Nat.pos_of_ne_zero fun hz => (of_decide_eq_false hnzB)
                (BitVec.eq_of_toNat_eq hz)
            · c0_hstraight; exact hJnz () fun h5 => absurd h5 (of_decide_eq_false hne5B)
        · c0_hstraight; refine wp_jnz_split' (fun h4B => ?_) (fun _ => ?_)
          · c0_hstraight; exact hJop () (Or.inl (of_decide_eq_true h4B))
          · c0_hstraight; refine wp_jnz_split' (fun h5B => ?_) (fun _ => hJ2 () trivial)
            c0_hstraight; exact hJop () (Or.inr (of_decide_eq_true h5B))
    · c0_hstraight; refine wp_jnz_split' (fun hop4B => ?_) (fun _ => hJ1 () trivial)
      c0_hstraight; refine wp_jnz_split' (fun ha1ZB => ?_) (fun _ => hJ1 () trivial)
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hJ1 () trivial)
      c0_hfast_nobound
      have hop4 : nr.op = NodeOp.intPos.toUInt16 := UInt16.toNat_inj.mp
        (by rw [← hopBv, of_decide_eq_true hop4B]; rfl)
      have ha1Z : nr.a1.toNat = 0 := by
        have h1 : rawC.a1 = 0#32 := of_decide_eq_true ha1ZB
        rw [ha1C] at h1; exact congrArg BitVec.toNat h1
      have hex0 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat = some [] := by
        rw [ha1Z]; rfl
      refine hfinI (1#64 ||| (0x10000000000000#64 <<< 1#64)) 0 (by decide) (by decide) (by decide)
        (by decide) ((ht.1 harLit).1 (Or.inl hop4)) fun ival hih => ?_
      rw [(hih.1 cur hcL nr [] hnr harLit hex0).1 hop4]; rfl
  · let raw0 := rawNodeRec in0 cert tid.toNat; have hf0 := raw_opar_nat hctx htidD hnr0
    have hnoUnwrap : Jtr (tid, rawNodeAddr p0 pC in0 cert tid.toNat,
        raw0.op_ar &&& 0xFFFF#32, raw0.op_ar >>> (OfNat.ofNat 16 : Val i32), ()) m :=
      hJtr _ ⟨tid.toNat, nr0, rfl, htidD, hnr0, rfl, hf0.2.2.1, hf0.2.2.2, Or.inl rfl⟩
    c0_hstraight; refine wp_jnz_split' (fun hasNeB => ?_) (fun _ => hnoUnwrap)
    c0_hstraight; refine wp_jnz_split' (fun har1B => ?_) (fun _ => hnoUnwrap)
    c0_hstraight; refine wp_jnz_split' (fun hopTRB => ?_) (fun _ => hnoUnwrap)
    have har1 : nr0.ar = .inline1 := by
      have h2 := congrArg BitVec.toNat (of_decide_eq_true har1B : (raw0.op_ar >>> 16) = 1#32)
      dsimp only [raw0] at h2; rw [hf0.2.2.2] at h2; exact (arityCode_of_toUInt16_toNat h2).2.1 rfl
    have hopTR : nr0.op = NodeOp.toReal.toUInt16 := by
      have h2 := congrArg BitVec.toNat (of_decide_eq_true hopTRB : (raw0.op_ar &&& 0xFFFF#32) =
        0x0030#32)
      dsimp only [raw0] at h2; rw [hf0.2.2.1] at h2; exact UInt16.toNat_inj.mp h2
    have ha0Lt : nr0.a0.toNat < d.nNodes := Nat.lt_trans ((hb0.2.2.2.2.2.2.2.2.2.2.2.1 har1).1)
      htidD
    obtain ⟨nr1, hnr1⟩ := dagView_nodeRec?_of_lt ha0Lt
    have hf1 := raw_opar_nat hctx ha0Lt hnr1
    refine wp_load_nr_a0 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
    have ha0Eq : raw0.a0.toNat = nr0.a0.toNat := by rw [hf0.1]; rfl
    refine wp_naddr hAddr hdag hm rfl rfl (by dsimp only [Arg.val]; rw [ha0Eq, hnbEq]; exact ha0Lt)
      ?_
    refine wp_load_nr_op_ar hdag hm (nid := raw0.a0.toNat) (by rw [ha0Eq, hnbEq]; exact ha0Lt)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    refine wp_load_nr_op_ar hdag hm (nid := raw0.a0.toNat) (by rw [ha0Eq, hnbEq]; exact ha0Lt)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    exact hJtr _ ⟨nr0.a0.toNat, nr1, ha0Eq, ha0Lt, hnr1, by dsimp only [Arg.val]; rw [ha0Eq],
      by change ((rawNodeRec in0 cert raw0.a0.toNat).op_ar &&& 0xFFFF#32).toNat = _
         rw [ha0Eq]; exact hf1.2.2.1,
      by change ((rawNodeRec in0 cert raw0.a0.toNat).op_ar >>> 16).toNat = _
         rw [ha0Eq]; exact hf1.2.2.2,
      Or.inr ⟨of_decide_eq_true hasNeB, ((ht0.2.1 har1).1 hopTR).1, har1, hopTR, rfl⟩⟩
/-! ## 3. Linear Accumulator Algebra, Stack Helpers, & `cpc_lin_accum_expr_wp` -/

private theorem wp_pool_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) {aIn0 aCert : Arg Val i64} {aNid :
    Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    (hdag : RawDagFramed true aIn0.val in0 aCert.val cert) (hm : (bytes aIn0.val in0 ⋆ bytes
    aCert.val cert ⋆ R) m) (hk : wp Γ Q X (k (rawLocalPoolBase (decide ((probHdrAt
    in0).toWire.nNodes.toNat ≤ aNid.val.toNat)) aIn0.val aCert.val in0 cert, ())) m) : wp Γ Q X
    (Expr.call (as := [i64, i64, i32]) "cpc_node_pool_base" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; exact hPoolBase _ m _ X ⟨in0, cert, R, hdag, hm, hk⟩
private theorem wp_pool_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hRd32
    : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List
    UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind ×
    FunSig)} {aNd : Array ValidNodeInfo} {R : Mem 64 → Prop} {nid : Nat} {aBase aIdx : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont rs} (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy
    aNd) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m) (hbase : aBase.val = rawLocalPoolBase (decide
    ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) p0 pC in0 cert) (hidx : aIdx.val.toNat < ((⟨p, c⟩
    : DagView).poolForNode nid).size) (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid).getD
    aIdx.val.toNat 0).toBitVec, ())) m) : wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32"
    (aBase, aIdx, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  apply wp_call_of_spec; dsimp only [vals]
  by_cases hlt : nid < p.nodes.size
  · have hge : ¬ (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by rw [← hpHdr, ← hnP]; omega
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases prob_pool_eq_u32AtBytes hctx.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    refine hRd32 _ m _ X ⟨p0, in0, p.header.layout.poolOff / 4, bytes pC cert ⋆ R,
      by rw [hbase]; unfold rawLocalPoolBase
         rw [decide_eq_false hge, ← hpHdr, show 4 * (p.header.layout.poolOff / 4) =
           p.header.layout.poolOff by omega]; rfl,
      hctx.1.2.1, by omega, by framecalc using hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk
  · have hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by rw [← hpHdr, ← hnP]; omega
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    refine hRd32 _ m _ X ⟨pC, cert, c.header.layout.poolXOff / 4, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp only [rawLocalPoolBase, hge, decide_true, ↓reduceIte, ← hcHdr]
         rw [show 4 * (c.header.layout.poolXOff / 4) = c.header.layout.poolXOff by omega],
      (rawDagCtx_bounds hctx).2.1, by omega, by framecalc using hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk
private theorem gd_eq {α : Type} (l : List α) (i : Nat) (x d : α) (hi : i < l.length) :
    (l.set i x).getD i d = x := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
private theorem gd_ne {α : Type} (l : List α) (i j : Nat) (x d : α) (hne : i ≠ j) : (l.set i
    x).getD j d = l.getD j d := by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
private theorem map_set {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) : (l.set i x).map f
    = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ _ => simp [ih]
private theorem gd_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) : (l.map f).getD i
    (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
private theorem foldl_add_init {R α : Type} [RealField R] (f : α → R) :
    ∀ (xs : List α) (init d : R), xs.foldl (fun s x => s + f x) (init + d) = xs.foldl (fun s x => s
      + f x) init + d
  | [], _, _ => rfl
  | x :: xs, init, d => by
    simp only [List.foldl_cons]; rw [show init + d + f x = (init + f x) + d by
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm d (f x), ←
        Lean.Grind.AddCommMonoid.add_assoc], foldl_add_init f xs (init + f x) d]
private theorem foldl_cgr {R : Type} [RealField R] {f g : Nat → R} :
    ∀ {n : Nat} (init : R), (∀ j < n, f j = g j) → (List.range n).foldl (fun s j => s + f j) init =
      (List.range n).foldl (fun s j => s + g j) init
  | 0, _, _ => rfl
  | m + 1, init, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil, foldl_cgr init (fun j hj => h j (by omega)), h m (by omega)]
private theorem laer_z {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int} {d : Int} (h0 :
    0 < acc.length) : linAccEvalReal varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalReal varVal
    acc + RealField.ofInt d := by
  unfold linAccEvalReal; rw [List.length_set, gd_eq _ 0 _ 0 h0, RealField.ofInt_add]
  rw [foldl_cgr _ (fun k _ => by rw [gd_ne _ 0 (k + 1) _ 0 (by omega)]), foldl_add_init]
private theorem foldl_add_at {R : Type} [RealField R] (g : Nat → R) :
    ∀ (n k0 : Nat) (init δ : R), k0 < n → (List.range n).foldl (fun s k => s + if k = k0 then g k +
      δ else g k) init = (List.range n).foldl (fun s k => s + g k) init + δ
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k0, init, δ, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hkm : k0 = m
    · subst hkm; rw [foldl_cgr (g := g) init (fun k hk' => by simp [show k ≠ k0 by omega])]
      simp only [↓reduceIte, Lean.Grind.AddCommMonoid.add_assoc]
    · rw [foldl_add_at g m k0 init δ (by omega)]; simp only [Ne.symm hkm, ↓reduceIte]
      rw [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm δ (g m), ←
        Lean.Grind.AddCommMonoid.add_assoc]
private theorem laer_v {R : Type} [RealField R] (varVal : Nat → R) {acc : List Int} {v : Nat} {d :
    Int} (hv1 : 1 ≤ v) (hvLt : v < acc.length) : linAccEvalReal varVal (acc.set v (acc.getD v 0 +
    d)) = linAccEvalReal varVal acc + RealField.ofInt d * varVal v := by
  unfold linAccEvalReal; rw [List.length_set, gd_ne _ v 0 _ 0 (by omega)]
  let g : Nat → R := fun k => RealField.ofInt (acc.getD (k + 1) 0) * varVal (k + 1)
  rw [foldl_cgr (g := fun k => if k = v - 1 then g k + RealField.ofInt d * varVal v else g k)
    _ (fun m _ => by
      by_cases hmv : m = v - 1 <;> simp only [hmv, ↓reduceIte] <;> dsimp only [g]
      · rw [show v - 1 + 1 = v by omega, gd_eq _ v _ 0 hvLt, RealField.ofInt_add,
          Lean.Grind.Semiring.right_distrib]
      · rw [gd_ne _ v (m + 1) _ 0 (by omega)]),
    foldl_add_at g (acc.length - 1) (v - 1) _ (RealField.ofInt d * varVal v) (by omega)]
private theorem ofI_sum {R : Type} [RealField R] (g : Nat → Int) :
    ∀ n : Nat, RealField.ofInt (((List.range n).map g).sum) = (List.range n).foldl (fun s j => s +
      RealField.ofInt (g j)) (0 : R)
  | 0 => RealField.ofInt_zero
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      List.foldl_cons, List.foldl_nil, RealField.ofInt_add, ofI_sum g n]
private theorem ofI_laei {R : Type} [RealField R] (varVal : Nat → Int) (acc : List Int) :
    RealField.ofInt (R := R) (linAccEvalInt varVal acc) = linAccEvalReal (fun v => RealField.ofInt
    (varVal v)) acc := by
  unfold linAccEvalInt linAccEvalReal
  rw [RealField.ofInt_add, Lean.Grind.AddCommMonoid.add_comm (RealField.ofInt (acc.getD 0 0)),
    ofI_sum, foldl_cgr
    (g := fun j => RealField.ofInt (acc.getD (j + 1) 0) * RealField.ofInt (varVal (j + 1))) _
    (fun _ _ => RealField.ofInt_mul _ _),
    ← foldl_add_init (fun j =>
      RealField.ofInt (acc.getD (j + 1) 0) * RealField.ofInt (varVal (j + 1))),
    Lean.Grind.AddCommMonoid.zero_add]
private theorem laei_z (varVal : Nat → Int) {acc : List Int} {d : Int}
    (h0 : 0 < acc.length) :
    linAccEvalInt varVal (acc.set 0 (acc.getD 0 0 + d)) = linAccEvalInt varVal acc + d :=
  (RealField.ofInt_inj (R := Rat)).mp (by rw [ofI_laei, laer_z _ h0, RealField.ofInt_add,
      ofI_laei])
private theorem laei_v (varVal : Nat → Int) {acc : List Int} {v : Nat} {d : Int}
    (hv1 : 1 ≤ v) (hvLt : v < acc.length) :
    linAccEvalInt varVal (acc.set v (acc.getD v 0 + d)) = linAccEvalInt varVal acc + d * varVal v
      :=
  (RealField.ofInt_inj (R := Rat)).mp (by rw [ofI_laei, laer_v _ hv1 hvLt, RealField.ofInt_add,
      RealField.ofInt_mul, ofI_laei])
private def stkPairs (sW : List (BitVec 64)) (sp : Nat) : List (Nat × Int) := (List.range sp).map
    fun i => ((sW.getD (2 * i) 0#64).toNat, (sW.getD (2 * i + 1) 0#64).toInt)
private def stkEvalInt (ival : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (t, s) :: rest => s * ival t + stkEvalInt ival rest
private def stkEvalReal {R : Type} [RealField R] (nval : Nat → R) : List (Nat × Int) → R
  | [] => 0
  | (t, s) :: rest => RealField.ofInt s * nval t + stkEvalReal nval rest
private theorem sei_app (ival : Nat → Int) (xs ys : List (Nat × Int)) : stkEvalInt ival (xs ++ ys)
    = stkEvalInt ival xs + stkEvalInt ival ys := by
  induction xs with
  | nil => simp [stkEvalInt]
  | cons p _ ih => rcases p with ⟨t, s⟩; simp only [List.cons_append, stkEvalInt, ih]; omega
private theorem ser_app {R : Type} [RealField R] (nval : Nat → R) (xs ys : List (Nat × Int)) :
    stkEvalReal nval (xs ++ ys) = stkEvalReal nval xs + stkEvalReal nval ys := by
  induction xs with
  | nil => simp [stkEvalReal, Lean.Grind.AddCommMonoid.zero_add]
  | cons p _ ih =>
    rcases p with ⟨t, s⟩
    simp only [List.cons_append, stkEvalReal, ih, Lean.Grind.AddCommMonoid.add_assoc]
private theorem sp_succ (sW : List (BitVec 64)) (sp : Nat) : stkPairs sW (sp + 1) = stkPairs sW sp
    ++ [((sW.getD (2 * sp) 0#64).toNat, (sW.getD (2 * sp + 1) 0#64).toInt)] := by
  simp [stkPairs, List.range_succ]
private theorem sp_cgr {s1 s2 : List (BitVec 64)} {sp : Nat}
    (h : ∀ i < 2 * sp, s1.getD i 0#64 = s2.getD i 0#64) : stkPairs s1 sp = stkPairs s2 sp :=
  List.map_congr_left fun i hi => by
    have := List.mem_range.mp hi; rw [h (2 * i) (by omega), h (2 * i + 1) (by omega)]
private theorem sp_p1 {sW : List (BitVec 64)} {sp sCp : Nat} {t0 s0 : BitVec 64} (hsp : sp < sCp)
    (hlen : sW.length = 2 * sCp) : stkPairs ((sW.set (2 * sp) t0).set (2 * sp + 1) s0) (sp + 1) =
    stkPairs sW sp ++ [(t0.toNat, s0.toInt)] := by
  rw [sp_succ]
  have hpre : stkPairs ((sW.set (2 * sp) t0).set (2 * sp + 1) s0) sp = stkPairs sW sp :=
    sp_cgr fun i hi => by
      rw [gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega)]
  rw [hpre, gd_ne _ _ _ _ _ (by omega), gd_eq _ _ _ _ (by omega), gd_eq _ _ _ _
    (by simp [hlen]; omega)]
private theorem sp_p2 {sW : List (BitVec 64)} {sp sCp : Nat} {t0 s0 t1 s1 : BitVec 64} (hsp : sp +
    2 ≤ sCp) (hlen : sW.length = 2 * sCp) : stkPairs ((((sW.set (2 * sp) t0).set (2 * sp + 1)
    s0).set (2 * (sp + 1)) t1).set (2 * (sp + 1) + 1) s1) (sp + 2) = stkPairs sW sp ++ [(t0.toNat,
    s0.toInt), (t1.toNat, s1.toInt)] := by
  have h1 := sp_p1 (sW := (sW.set (2 * sp) t0).set (2 * sp + 1) s0) (sp := sp + 1) (sCp := sCp) (t0
    := t1) (s0 := s1) (by omega) (by simp [hlen])
  have h0 := sp_p1 (sW := sW) (sp := sp) (sCp := sCp) (t0 := t0) (s0 := s0) (by omega) hlen
  rw [show sp + 2 = (sp + 1) + 1 by omega, h1, h0, List.append_assoc]; rfl
private theorem carve_stk {sB : BitVec 64} {rB : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : sB.toNat + rB < 2 ^ 64) (hm : (region sB rB ⋆ R) m) :
    let sCp := rB / 16; ∃ sW : List (BitVec 64), sW.length = 2 * sCp ∧
      (array (t := i64) sB sW ⋆
        region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ R) m := by
  dsimp only
  obtain ⟨sW, hlen, hm1⟩ := region_carve_array64_frame (cnt := 2 * (rB / 16)) (by omega) (by omega)
    hm
  rw [show 8 * (2 * (rB / 16)) = 16 * (rB / 16) by omega] at hm1
  exact ⟨sW, hlen, by framecalc using hm1⟩
private theorem uncarve_stk {sB : BitVec 64} {rB : Nat} {sW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : sB.toNat + rB < 2 ^ 64) (hlen : sW.length = 2 * (rB / 16)) (hm : (array (t
    := i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ R) m) :
    (region sB rB ⋆ R) m := by
  let cap16 := 16 * (rB / 16)
  have hmA : (array64 sB sW ⋆ (region (sB + BitVec.ofNat 64 cap16) (rB - cap16) ⋆ R)) m := by
    rw [array64_eq_array]; framecalc using hm
  have hr1 : (region sB cap16 ⋆
      (region (sB + BitVec.ofNat 64 cap16) (rB - cap16) ⋆ R)) m :=
    sep_mono (P := array64 sB sW) (P' := region sB cap16) (fun _ h => by
      have h1 := array64_to_region_len hlen (by omega) h
      rwa [show 8 * (2 * (rB / 16)) = cap16 by omega] at h1) hmA
  have hr2 : ((region sB cap16 ⋆
      region (sB + BitVec.ofNat 64 cap16) (rB - cap16)) ⋆ R) m := by framecalc using hr1
  rwa [region_merge_of_sum rfl (by omega : cap16 + (rB - cap16) = rB) (by omega)] at hr2
private def dagNval {R : Type} [RealField R] (d : DagView)
    (ival : Nat → Int) (rval : Nat → R) (tid : Nat) : R :=
  if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
private theorem dagNval_int {R : Type} [RealField R] {d : DagView}
    {ival : Nat → Int} {rval : Nat → R} {tid : Nat} (h : d.nodeSortExt tid = .int) :
    dagNval d ival rval tid = RealField.ofInt (ival tid) := by simp [dagNval, h]
private theorem dagNval_real {R : Type} [RealField R] {d : DagView}
    {ival : Nat → Int} {rval : Nat → R} {tid : Nat} (h : d.nodeSortExt tid = .real) :
    dagNval d ival rval tid = rval tid := by simp [dagNval, h]
private theorem sei_rng (ival : Nat → Int) (f : Nat → Nat) (sc : Int) :
    ∀ n : Nat, stkEvalInt ival ((List.range n).map fun j => (f j, sc)) = sc * ((List.range n).map
      fun j => ival (f j)).sum
  | 0 => by simp [stkEvalInt]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, sei_app, List.sum_append, sei_rng ival f
      sc n]
    simp only [List.map_cons, List.map_nil, stkEvalInt, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [Int.mul_add, Int.add_comm]
private theorem ser_rng {R : Type} [RealField R] (nval : Nat → R)
    (f : Nat → Nat) (sc : Int) :
    ∀ n : Nat, stkEvalReal nval ((List.range n).map fun j => (f j, sc)) = RealField.ofInt sc *
      (List.range n).foldl (fun s j => s + nval (f j)) (0 : R)
  | 0 => by simp [stkEvalReal, Lean.Grind.Semiring.mul_zero]
  | n + 1 => by
    rw [List.range_succ, List.map_append, ser_app, List.foldl_append, ser_rng nval f sc n]
    simp only [List.map_cons, List.map_nil, stkEvalReal, List.foldl_cons, List.foldl_nil,
      Lean.Grind.AddCommMonoid.add_zero, Lean.Grind.Semiring.left_distrib]
private theorem sei_pool {d : DagView} {ival : Nat → Int} (hih : IsIntHom d ival) {tid : Nat} {nr :
    NodeRec} (sc : Int) (htid : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har : nr.ar =
    .pooled) (hop : nr.op = NodeOp.intAdd.toUInt16) (ha1Ge : 2 ≤ nr.a1.toNat) (hpb : nr.a0.toNat +
    nr.a1.toNat ≤ (d.poolForNode tid).size) : stkEvalInt ival ((List.range nr.a1.toNat).map fun j
    => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc)) = sc * ival tid := by
  rw [sei_rng, (hih.2 tid htid nr hnr).2.2.2.2.1 har hop ha1Ge]
  congr 1; congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
private theorem ser_pool {R : Type} [RealField R] {d : DagView} {ival : Nat → Int} {rval : Nat → R}
    (hrh : IsRealHom d ival rval) {tid : Nat} {nr : NodeRec} (sc : Int) (htid : tid < d.nNodes)
    (hnr : d.nodeRec? tid = some nr) (har : nr.ar = .pooled) (ha1Ge : 2 ≤ nr.a1.toNat) (hpb :
    nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid).size) (hcase : (d.nodeSortExt tid = .int ∧
    nr.op = NodeOp.intAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]?
    = some ck → d.nodeSortExt ck.toNat = .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op =
    NodeOp.realAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]? = some
    ck → d.nodeSortExt ck.toNat = .real)) : stkEvalReal (dagNval d ival rval) ((List.range
    nr.a1.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc)) =
    RealField.ofInt sc * dagNval d ival rval tid := by
  rw [ser_rng]; congr 1
  rcases hcase with ⟨hsortI, hopI, hchI⟩ | ⟨hsortR, hopR, hchR⟩
  · have hival : ival tid = ((List.range nr.a1.toNat).map fun k => ival ((d.poolForNode tid).getD
      (nr.a0.toNat + k) 0).toNat).sum := by
      rw [(hrh.1.2 tid htid nr hnr).2.2.2.2.1 har hopI ha1Ge]; congr 1
      apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    rw [dagNval_int hsortI, hival, ofI_sum]; exact foldl_cgr _ fun m hm => by
      have hlt : nr.a0.toNat + m < (d.poolForNode tid).size := by omega
      have hget := Array.getElem?_eq_getElem (xs := d.poolForNode tid) hlt
      rw [Array.getD_eq_getD_getElem?, hget, Option.getD_some, dagNval_int (hchI m hm _ hget)]
  · rw [dagNval_real hsortR, (hrh.2.2 tid htid nr hnr).2.2.2.2.2.1 har hopR ha1Ge]
    have hc : ∀ (n : Nat) (init : R), n ≤ nr.a1.toNat →
        (List.range n).foldl (fun s j =>
          s + dagNval d ival rval ((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat) init =
        (List.range n).foldl (fun acc j =>
          match (d.poolForNode tid)[nr.a0.toNat + j]? with
          | some ck => acc + rval ck.toNat | none => acc) init := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro init hm
        have hget := Array.getElem?_eq_getElem (xs := d.poolForNode tid) (i := nr.a0.toNat + m)
          (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_nil, ih init (by omega), Array.getD_eq_getD_getElem?, hget,
          Option.getD_some, dagNval_real (hchR m (by omega) _ hget)]
    exact hc _ _ (Nat.le_refl _)
private theorem wp_mul_i64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hMul : Γ.Has "cpc_lin_mul_i64" cpcLinMulI64Spec)
    {aA aB : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ r : Val i64,
      ((r &&& 1#64) = 1#64 →
        let pv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
        (-0x10000000000000 < pv) ∧ pv < 0x10000000000000 ∧ (r >>> 1).toNat < 0x20000000000000 ∧
        pv = aA.val.toInt * aB.val.toInt) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_lin_mul_i64" (aA, aB, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; exact hMul _ m _ X hk
private theorem wp_read_const {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hReadC : Γ.Has "cpc_lin_read_const" cpcLinReadConstSpec)
    {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)}
    {aNd : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aTid : Arg Val i32} {aAs : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (haIn0 : aIn0.val = p0) (haCert : aCert.val = pC)
    (htid : aTid.val.toNat < (⟨p, c⟩ : DagView).nNodes) (has : aAs.val.toNat ≤ 1)
    (hk : ∀ r : Val i64,
      ((r &&& 1#64) = 1#64 →
        let d : DagView := ⟨p, c⟩; let cv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
        (-0x10000000000000 < cv) ∧ cv < 0x10000000000000 ∧ (r >>> 1).toNat < 0x20000000000000 ∧
        (if aAs.val = 0#64 then d.nodeSortExt aTid.val.toNat = .int ∧ ∀ ival, IsIntHom d ival →
          ival aTid.val.toNat = cv
        else (d.nodeSortExt aTid.val.toNat = .int ∧ ∀ ival, IsIntHom d ival → ival aTid.val.toNat =
          cv) ∨ (d.nodeSortExt aTid.val.toNat = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat →
          Int) (rval : Nat → R), IsRealHom d ival rval → rval aTid.val.toNat = RealField.ofInt
          cv))) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i64]) "cpc_lin_read_const"
      (aIn0, aCert, aTid, aAs, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hReadC _ m _ X ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htid, has, hm, hk⟩
private theorem wp_ld_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64
    → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs.getD i 0#64)) m) : wp Γ Q X (.load i64 a
    k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (by rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm) ?_
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rwa [← hgd]
private theorem wp_st_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val
    i64} {cont : Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha
    : a.val = base + BitVec.ofNat 64 (8 * i)) (hcont : ∀ m', (array (t := i64) base (xs.set i
    v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont
private theorem mul8_ofNat {x : Val i64} (hx : 8 * x.toNat < 2 ^ 64) : x * (8 : Val i64) =
    BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq; change (x * 8#64).toNat = _
  rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl, BitVec.toNat_ofNat, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]
private theorem bv64_shl1_toNat {x : Val i64} (hx : 2 * x.toNat < 2 ^ 64) : (x <<< (OfNat.ofNat 1 :
    Val i64)).toNat = 2 * x.toNat := by
  change (x <<< 1#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (1#64).toNat = 1 from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]; omega
private def LCons (d : DagView) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (aS : Nat)
    (aW0 aW sW : List (BitVec 64)) (sp : Nat) : Prop :=
  if aS = 0 then ∀ ival, IsIntHom d ival → linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat)
    (aW.map BitVec.toInt) + stkEvalInt ival (stkPairs sW sp) = linAccEvalInt (fun v => ival
    (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) + scale * ival rT
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
      let nval := dagNval d ival rval
      linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW.map BitVec.toInt) + stkEvalReal
        nval (stkPairs sW sp) = linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW0.map
        BitVec.toInt) + RealField.ofInt scale * nval rT
private def LPop (d : DagView) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (aS : Nat)
    (aW0 aW sW : List (BitVec 64)) (sp1 tid : Nat) (sc : Int) : Prop :=
  if aS = 0 then ∀ ival, IsIntHom d ival → linAccEvalInt (fun v => ival (vmT.getD (v - 1) 0).toNat)
    (aW.map BitVec.toInt) + stkEvalInt ival (stkPairs sW sp1) + sc * ival tid = linAccEvalInt (fun
    v => ival (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) + scale * ival rT
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
      let nval := dagNval d ival rval
      linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW.map BitVec.toInt) + stkEvalReal
        nval (stkPairs sW sp1) + RealField.ofInt sc * nval tid = linAccEvalReal (fun v => nval
        (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) + RealField.ofInt scale * nval rT
private abbrev LMem (p0 pC pW pS : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars rB : Nat)
    (aW sW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ array (t := i64) sB
    sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F
private abbrev LBnd (aW : List (BitVec 64)) (nVars : Nat) : Prop := ∀ v < nVars, -0x10000000000000
    < (aW.getD v 0#64).toInt ∧ (aW.getD v 0#64).toInt < 0x10000000000000
private abbrev LSort (d : DagView) (aS t : Nat) : Prop := t < d.nNodes ∧ (if aS = 0 then
    d.nodeSortExt t = .int else d.nodeSortExt t = .int ∨ d.nodeSortExt t = .real)
private abbrev LStk (d : DagView) (sW : List (BitVec 64)) (aS sp : Nat) : Prop := ∀ i < sp, LSort d
    aS (sW.getD (2 * i) 0#64).toNat
private def LState (d : DagView) (p0 pC pW pS : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (nVars aS rB : Nat)
    (aW0 : List (BitVec 64)) (F : Mem 64 → Prop) (sp : Nat) (m : Mem 64) : Prop :=
  sp ≤ rB / 16 ∧ ∃ (aW sW : List (BitVec 64)), aW.length = nVars ∧ sW.length = 2 * (rB / 16) ∧ LMem
    p0 pC pW pS in0 cert st nVars rB aW sW F m ∧ LBnd aW nVars ∧ LStk d sW aS sp ∧ LCons d vmT rT
    scale aS aW0 aW sW sp
private theorem wp_fwd_P1 {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (P : Val t → Mem 64 → Prop) {J : Cont [t]} (hJ : ∀ x m', P x m' → J (x, ()) m')
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J' : Cont [t], (∀ x m', P x m' → J' (x, ()) m') → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons (fun p => .jump J (Arg.var p.1, ())) .nil)
      entry) m :=
  wp_join_grp (fun (x, ()) m' => P x m') (fun ⟨x, ⟨⟩⟩ m' hp => hJ x m' hp) (fun J' hJ' => h J' fun
    x m' hp => hJ' (x, ()) m' hp)
private theorem stk_off_even {sp1 : Val i64} (h : 16 * sp1.toNat < 2 ^ 64) : (sp1 <<< (OfNat.ofNat
    1 : Val i64)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 * sp1.toNat)) := by
  rw [mul8_ofNat (by rw [bv64_shl1_toNat (by omega)]; omega), bv64_shl1_toNat (by omega)]
private theorem stk_off_odd {sp1 : Val i64} (h : 16 * sp1.toNat + 8 < 2 ^ 64) : ((sp1 <<<
    (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)) * (8 : Val i64) = BitVec.ofNat 64 (8 * (2 *
    sp1.toNat + 1)) := by
  have h1 : ((sp1 <<< (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)).toNat = 2 * sp1.toNat + 1 := by
    change ((sp1 <<< (OfNat.ofNat 1 : Val i64)) + 1#64).toNat = _
    rw [BitVec.toNat_add, bv64_shl1_toNat (by omega), show (1#64).toNat = 1 from rfl]; omega
  rw [mul8_ofNat (by rw [h1]; omega), h1]
private theorem stk_addr_even {rsP sB : BitVec 64} {idx : Val i64} (heq : rsP = sB) (h : 16 *
    idx.toNat < 2 ^ 64) : rsP + (idx <<< (OfNat.ofNat 1 : Val i64)) * (8 : Val i64) = sB +
    BitVec.ofNat 64 (8 * (2 * idx.toNat)) := by rw [heq]; exact congrArg (sB + ·) (stk_off_even h)
private theorem stk_addr_odd {rsP sB : BitVec 64} {idx : Val i64} (heq : rsP = sB) (h : 16 *
    idx.toNat + 8 < 2 ^ 64) : rsP + ((idx <<< (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)) * (8 :
    Val i64) = sB + BitVec.ofNat 64 (8 * (2 * idx.toNat + 1)) := by
  rw [heq]; exact congrArg (sB + ·) (stk_off_odd h)
section LinAccStep
variable {d : DagView} {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState} {vmT :
  List UInt32} {rT : Nat} {scale : Int} {nVars aS rB sp1 tid : Nat} {aW0 aW sW : List (BitVec 64)}
  {F : Mem 64 → Prop} {m' : Mem 64}
private theorem lstate_var {v : Nat} {sc nv : BitVec 64} (hsp1Le : sp1 ≤ rB / 16) (haL : aW.length
    = nVars) (hsL : sW.length = 2 * (rB / 16)) (hv1 : 1 ≤ v) (hvLt : v < nVars) (hvmAt : (vmT.getD
    (v - 1) 0).toNat = tid) (hnvEq : nv.toInt = (aW.getD v 0#64).toInt + sc.toInt) (hnvLo :
    -0x10000000000000 < nv.toInt) (hnvHi : nv.toInt < 0x10000000000000) (hm' : LMem p0 pC pW pS in0
    cert st nVars rB (aW.set v nv) sW F m') (haccB : LBnd aW nVars) (hstkK : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) : LState d p0 pC pW pS in0 cert st
    vmT rT scale nVars aS rB aW0 F sp1 m' := by
  refine ⟨hsp1Le, aW.set v nv, sW, by rw [List.length_set, haL], hsL, hm', ?_,
    hstkK, ?_⟩
  · intro j hj; by_cases hjv : j = v
    · subst hjv; rw [gd_eq _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
    · rw [gd_ne _ _ _ _ _ (Ne.symm hjv)]; exact haccB j hj
  · have hms : (aW.set v nv).map BitVec.toInt = (aW.map BitVec.toInt).set v ((aW.map
      BitVec.toInt).getD v 0 + sc.toInt) := by
      rw [map_set, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map, hnvEq]
    unfold LCons; unfold LPop at hpop
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop ⊢
    · intro ival hih
      rw [hms, laei_v _ hv1 (by rw [List.length_map, haL]; exact hvLt), hvmAt]; have hp := hpop
        ival hih; omega
    · intro R _ ival rval hrh
      rw [hms, laer_v _ hv1 (by rw [List.length_map, haL]; exact hvLt), hvmAt,
        Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm (RealField.ofInt
        sc.toInt * _), ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_zero {sc cv : Int} {nv : BitVec 64} (hnvPos : 0 < nVars) (hsp1Le : sp1 ≤ rB
    / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hnvEq : nv.toInt = (aW.getD
    0 0#64).toInt + sc * cv) (hnvLo : -0x10000000000000 < nv.toInt) (hnvHi : nv.toInt <
    0x10000000000000) (hm' : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 nv) sW F m') (haccB :
    LBnd aW nVars) (hstkK : LStk d sW aS sp1) (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hcv : if aS = 0 then ∀ ival, IsIntHom d ival → ival tid = cv else ∀ (R : Type) [RealField R]
    (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval → dagNval d ival rval tid =
    RealField.ofInt cv) : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 F sp1 m'
    := by
  refine ⟨hsp1Le, aW.set 0 nv, sW, by rw [List.length_set, haL], hsL, hm', ?_,
    hstkK, ?_⟩
  · intro j hj; by_cases hj0 : j = 0
    · subst hj0; rw [gd_eq _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
    · rw [gd_ne _ _ _ _ _ (Ne.symm hj0)]; exact haccB j hj
  · have hms : (aW.set 0 nv).map BitVec.toInt = (aW.map BitVec.toInt).set 0 ((aW.map
      BitVec.toInt).getD 0 0 + sc * cv) := by
      rw [map_set, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map, hnvEq]
    unfold LCons; unfold LPop at hpop
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hcv ⊢
    · intro ival hih
      rw [hms, laei_z _ (by rw [List.length_map, haL]; exact hnvPos), ← hcv ival hih]; have hp :=
        hpop ival hih; omega
    · intro R _ ival rval hrh
      rw [hms, laer_z _ (by rw [List.length_map, haL]; exact hnvPos), RealField.ofInt_mul, ← hcv R
        ival rval hrh, Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm
        (RealField.ofInt sc * _), ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_push1 {sc : Int} {t0 s0 : BitVec 64} (hsp1Lt : sp1 < rB / 16) (haL :
    aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0 cert st nVars
    rB aW ((sW.set (2 * sp1) t0).set (2 * sp1 + 1) s0) F m') (haccB : LBnd aW nVars) (hstkK : LStk
    d sW aS sp1) (ht0K : LSort d aS t0.toNat) (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hrel : if aS = 0 then ∀ ival, IsIntHom d ival → s0.toInt * ival t0.toNat = sc * ival tid else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
    RealField.ofInt s0.toInt * dagNval d ival rval t0.toNat = RealField.ofInt sc * dagNval d ival
    rval tid) : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 F (sp1 + 1) m' := by
  refine ⟨by omega, aW, _, haL, by rw [List.length_set, List.length_set, hsL], hm',
    haccB, ?_, ?_⟩
  · intro i hi; by_cases hisp : i < sp1
    · rw [gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega)]; exact hstkK i hisp
    · have hiEq : i = sp1 := by omega
      subst hiEq; rw [gd_ne _ _ _ _ _ (by omega), gd_eq _ _ _ _ (by omega)]; exact ht0K
  · unfold LCons; unfold LPop at hpop; rw [sp_p1 hsp1Lt hsL]
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hrel ⊢
    · intro ival hih; rw [sei_app]; simp only [stkEvalInt, Int.add_zero]
      rw [hrel ival hih, ← Int.add_assoc]; exact hpop ival hih
    · intro R _ ival rval hrh; rw [ser_app]
      simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
      rw [hrel R ival rval hrh, ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_push2 {sc : Int} {t0 s0 t1 s1 : BitVec 64} (hsp2Le : sp1 + 2 ≤ rB / 16) (haL
    : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0 cert st
    nVars rB aW ((((sW.set (2 * sp1) t0).set (2 * sp1 + 1) s0).set (2 * (sp1 + 1)) t1).set (2 *
    (sp1 + 1) + 1) s1) F m') (haccB : LBnd aW nVars) (hstkK : LStk d sW aS sp1) (ht0K : LSort d aS
    t0.toNat) (ht1K : LSort d aS t1.toNat) (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hrel : if aS = 0 then ∀ ival, IsIntHom d ival → s0.toInt * ival t0.toNat + s1.toInt * ival
    t1.toNat = sc * ival tid else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → RealField.ofInt s0.toInt * dagNval d ival rval t0.toNat +
    RealField.ofInt s1.toInt * dagNval d ival rval t1.toNat = RealField.ofInt sc * dagNval d ival
    rval tid) : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 F (sp1 + 2) m' := by
  refine ⟨hsp2Le, aW, _, haL, by simp only [List.length_set]; exact hsL, hm',
    haccB, ?_, ?_⟩
  · intro i hi; by_cases hisp : i < sp1
    · rw [gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega), gd_ne
        _ _ _ _ _ (by omega)]
      exact hstkK i hisp
    · by_cases hiEq : i = sp1
      · subst hiEq
        rw [gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega),
          gd_eq _ _ _ _ (by omega)]; exact ht0K
      · have hi1 : i = sp1 + 1 := by omega
        subst hi1; rw [gd_ne _ _ _ _ _ (by omega), gd_eq _ _ _ _
          (by simp only [List.length_set]; omega)]; exact ht1K
  · unfold LCons; unfold LPop at hpop; rw [sp_p2 hsp2Le hsL]
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hrel ⊢
    · intro ival hih; rw [sei_app]; simp only [stkEvalInt, Int.add_zero]
      rw [hrel ival hih, ← Int.add_assoc]; exact hpop ival hih
    · intro R _ ival rval hrh; rw [ser_app]
      simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
      rw [hrel R ival rval hrh, ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_pool {nr : NodeRec} {sc : Int} {stkC : List (BitVec 64)} (htL : tid <
    d.nNodes) (hnr : d.nodeRec? tid = some nr) (harP : nr.ar = .pooled) (ha1Ge : 2 ≤ nr.a1.toNat)
    (hpb : nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid).size) (hspP : sp1 + nr.a1.toNat ≤ rB /
    16) (haL : aW.length = nVars) (hsCL : stkC.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0
    cert st nVars rB aW stkC F m') (haccB : LBnd aW nVars) (hstkCK : LStk d stkC aS (sp1 +
    nr.a1.toNat)) (hstkCPairs : stkPairs stkC (sp1 + nr.a1.toNat) = stkPairs sW sp1 ++ ((List.range
    nr.a1.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc))) (hpop :
    LPop d vmT rT scale aS aW0 aW sW sp1 tid sc) (hcase0 : aS = 0 → nr.op = NodeOp.intAdd.toUInt16)
    (hcase1 : aS ≠ 0 → (d.nodeSortExt tid = .int ∧ nr.op = NodeOp.intAdd.toUInt16 ∧ ∀ j <
    nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]? = some ck → d.nodeSortExt ck.toNat =
    .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op = NodeOp.realAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck,
    (d.poolForNode tid)[nr.a0.toNat + j]? = some ck → d.nodeSortExt ck.toNat = .real)) : LState d
    p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 F (sp1 + nr.a1.toNat) m' := by
  refine ⟨hspP, aW, stkC, haL, hsCL, hm', haccB, hstkCK, ?_⟩
  unfold LCons; unfold LPop at hpop; rw [hstkCPairs]
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop ⊢
  · intro ival hih
    rw [sei_app, sei_pool hih sc htL hnr harP (hcase0 has0) ha1Ge hpb, ← Int.add_assoc]; exact hpop
      ival hih
  · intro R _ ival rval hrh; rw [ser_app, ser_pool hrh sc htL hnr harP ha1Ge hpb (hcase1 has0), ←
      Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem rot_stk_mem
    (h : (array (t := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
      bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ region (pS + BitVec.ofNat 64 (8 * nVars) +
      BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ F)) m') :
    LMem p0 pC pW pS in0 cert st nVars rB aW sW F m' := by unfold LMem; framecalc using h
private theorem rot_acc_mem
    (h : (array (t := i64) pS aW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t
      := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆ region (pS + BitVec.ofNat 64 (8 * nVars) +
      BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ F)) m') :
    LMem p0 pC pW pS in0 cert st nVars rB aW sW F m' := by unfold LMem; framecalc using h
private theorem rot_views
    (h : LMem p0 pC pW pS in0 cert st nVars rB aW sW F m') :
    let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
    (array (t := i64) sB sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t :=
      i64) pS aW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' ∧
    (array (t := i64) pS aW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t :=
      i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' ∧
    (bytes pC cert ⋆ (bytes p0 in0 ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ array (t :=
      i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' ∧
    (bytes p0 in0 ⋆ bytes pC cert ⋆
      (bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆
        array (t := i64) sB sW ⋆
        region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m' := by
  unfold LMem at h
  exact ⟨by framecalc using h, by framecalc using h, by framecalc using h, by framecalc using h⟩
private theorem lstate_init {rootBv : BitVec 32} {scBv : BitVec 64} (hcap4 : 4 ≤ rB / 16) (haL :
    aW0.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm2 : (bytes pW st.toBytes ⋆ (bytes p0
    in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆ array (t := i64) (pS + BitVec.ofNat 64 (8 *
    nVars)) ((sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv) ⋆ region (pS + BitVec.ofNat 64 (8 *
    nVars) + BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ F)) m') (haccB : ∀ w ∈ aW0,
    -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) (hrootK : LSort d aS rootBv.toNat) :
    LState d p0 pC pW pS in0 cert st vmT rootBv.toNat scBv.toInt nVars aS rB aW0 F 1 m' := by
  have hrt : (BitVec.setWidth 64 rootBv).toNat = rootBv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rootBv.isLt (by decide))]
  have hsp0 : stkPairs ((sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv) 1 =
      [(rootBv.toNat, scBv.toInt)] := by
    simpa [stkPairs, hrt] using sp_p1 (sW := sW) (sp := 0) (sCp := rB / 16)
      (t0 := BitVec.setWidth 64 rootBv) (s0 := scBv) (by omega) hsL
  refine ⟨by omega, aW0, (sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv, haL, by simp [hsL],
    by unfold LMem; framecalc using hm2, fun v hv => haccB _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _), fun i hi => ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rw [Nat.mul_zero, gd_ne _ 1 0 _ _ (by decide), gd_eq _ 0 _ _ (by omega), hrt]
    exact hrootK
  · unfold LCons; rw [hsp0]
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro _ _; simp [stkEvalInt]
    · intro _ _ _ _ _; simp [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
private theorem lpop_of_cons {sp : Nat} (hspEq : sp = sp1 + 1) (htid32 : tid = (sW.getD (2 * sp1)
    0#64).toNat) (hcons : LCons d vmT rT scale aS aW0 aW sW sp) : LPop d vmT rT scale aS aW0 aW sW
    sp1 tid (sW.getD (2 * sp1 + 1) 0#64).toInt := by
  unfold LPop; unfold LCons at hcons; rw [hspEq, sp_succ] at hcons
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hcons ⊢
  · intro ival hih; have hc := hcons ival hih; rw [sei_app] at hc
    simp only [stkEvalInt, Int.add_zero] at hc; rw [← Int.add_assoc] at hc; rwa [htid32]
  · intro R _ ival rval hrh; have hc := hcons R ival rval hrh; rw [ser_app] at hc
    simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero] at hc
    rw [← Lean.Grind.AddCommMonoid.add_assoc] at hc; rwa [htid32]
private theorem lstate_exit {Q : Post [i64]} {sp : Val i64}
    (hfit : (pS + BitVec.ofNat 64 (8 * nVars)).toNat + rB < 2 ^ 64)
    (hS : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 F sp.toNat m')
    (hQ : ∀ (r : BitVec 64) (aW' : List (BitVec 64)) (m1 : Mem 64),
      (r = 0#64 ∨ r = 1#64) → aW'.length = nVars →
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW' ⋆ region (pS +
        BitVec.ofNat 64 (8 * nVars)) rB ⋆ F) m1 →
      (r = 1#64 →
        (∀ w ∈ aW', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
        (if aS = 0 then ∀ ival, IsIntHom d ival → linAccEvalInt (fun v => ival (vmT.getD (v - 1)
          0).toNat) (aW'.map BitVec.toInt) = linAccEvalInt (fun v => ival (vmT.getD (v - 1)
          0).toNat) (aW0.map BitVec.toInt) + scale * ival rT
        else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
          let nval (t : Nat) : R := if d.nodeSortExt t == .int then RealField.ofInt (ival t) else
            rval t
          linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW'.map BitVec.toInt) =
            linAccEvalReal (fun v => nval (vmT.getD (v - 1) 0).toNat) (aW0.map BitVec.toInt) +
            RealField.ofInt scale * nval rT)) →
      Q (r, ()) m1) :
    Q (if sp = 0#64 then 1#64 else 0#64, ()) m' := by
  rcases hS with ⟨_, accS, stkS, haL, hsL, hmL, haccB, _, hcons⟩
  unfold LMem at hmL; have hr := uncarve_stk (m := m') hfit hsL (by framecalc using hmL)
  by_cases hsp0 : sp = 0#64 <;> simp only [hsp0, ↓reduceIte]
  · refine hQ 1#64 accS m' (Or.inr rfl) haL (by framecalc using hr) fun _ => ⟨?_, ?_⟩
    · intro w hw; rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
      have hgd : accS.getD i 0#64 = accS[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [← hgd]; exact haccB i (by omega)
    · unfold LCons at hcons; rw [hsp0, show (0#64 : BitVec 64).toNat = 0 from rfl] at hcons
      by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hcons ⊢
      · intro ival hih; have hc := hcons ival hih
        simp only [stkPairs, List.range_zero, List.map_nil, stkEvalInt, Int.add_zero] at hc
        exact hc
      · intro R _ ival rval hrh; have hc := hcons R ival rval hrh
        simp only [stkPairs, List.range_zero, List.map_nil, stkEvalReal,
          Lean.Grind.AddCommMonoid.add_zero] at hc; exact hc
  · exact hQ 0#64 accS m' (Or.inl rfl) haL (by framecalc using hr) (fun h => absurd h (by decide))

end LinAccStep
private theorem wp_tern1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {x : Val
    i32} {vT vF : Nat} {heq : _} {body : Tup Val [i32] → Expr Val Cont rs} (h : wp Γ Q X (body (if
    x = 1#32 then BitVec.ofNat 32 vT else BitVec.ofNat 32 vF, ())) m) : wp Γ Q X (.group (sig :=
    [[i32]]) (fun _ => .cons body .nil) fun ⟨J, ⟨⟩⟩ => .let_ (Op.mk (.cmp .eq i32 .bool heq)
    (Arg.var x, Arg.imm 1, ())) fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.jump J (Arg.imm vT, ())) (.jump J
    (Arg.imm vF, ()))) m := by
  refine wp_join_grp_mem (fun (v, ()) => v = if x = 1#32 then BitVec.ofNat 32 vT else BitVec.ofNat
    32 vF) (fun ⟨_, ⟨⟩⟩ hv => hv ▸ h) fun _ hJ => ?_
  c0_hstraight; refine wp_jnz_split' (fun hT => ?_) (fun hF => ?_)
  · have h1 : x = 1#32 := of_decide_eq_true hT; c0_hstraight; exact hJ _ (by simp [h1])
  · have h1 : x ≠ 1#32 := of_decide_eq_false hF; c0_hstraight; exact hJ _ (by simp [h1])
private theorem arity_of_op_ar {raw : CpcNodeRec} {nr : NodeRec} {k : Nat} (hf : (raw.op_ar >>>
    16).toNat = nr.ar.toUInt16.toNat) (hb : ((raw.op_ar >>> (OfNat.ofNat 16 : Val i32)) ==
    BitVec.ofNat 32 k) = true) (hk : k < 2 ^ 32) : (k = 1 → nr.ar = .inline1) ∧ (k = 2 → nr.ar =
    .inline2) ∧ (k = 3 → nr.ar = .pooled) := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hb); change (raw.op_ar >>> 16).toNat =
    (BitVec.ofNat 32 k).toNat at h1; rw [hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h1
  have ha := arityCode_of_toUInt16_toNat h1; exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
private theorem l_cap {pW wlen pS nvS : Val i64} {rB : Nat}
    (hnvLe : (nvS &&& 0xFFFFFFFF#64).toNat ≤ 0x04000001)
    (hwFit : pW.toNat + wlen.toNat < 2 ^ 64)
    (hscrEnd : pS.toNat + 8 * (nvS &&& 0xFFFFFFFF#64).toNat + rB = pW.toNat + wlen.toNat) :
    let nVars := (nvS &&& 0xFFFFFFFF#64).toNat; let sB := pS + BitVec.ofNat 64 (8 * nVars)
    let rsP : Val i64 := pS + ((nvS &&& 4294967295) <<< OfNat.ofNat 3)
    rsP = sB ∧ sB.toNat + rB < 2 ^ 64 ∧
    (((pW + wlen) - rsP) >>> OfNat.ofNat 4).toNat = rB / 16 := by
  dsimp only; have hshBv : ((nvS &&& 0xFFFFFFFF#64) <<< 3#64) = BitVec.ofNat 64 (8 * (nvS &&&
    0xFFFFFFFF#64).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', show (3#64).toNat = 3 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    change ((nvS &&& 0xFFFFFFFF#64).toNat * 8) % 2 ^ 64 = _; omega
  have heq : (pS + ((nvS &&& 4294967295) <<< OfNat.ofNat 3) : Val i64) =
      pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat) :=
    congrArg (pS + ·) hshBv
  have hsB : (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat)).toNat = pS.toNat + 8 * (nvS
    &&& 0xFFFFFFFF#64).toNat := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwE : (pW + wlen).toNat = pW.toNat + wlen.toNat := by rw [BitVec.toNat_add]; omega
  have hsub : ((pW + wlen) - (pS + BitVec.ofNat 64 (8 * (nvS &&& 0xFFFFFFFF#64).toNat))).toNat = rB
    := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hwE, hsB]; omega
  refine ⟨heq, by omega, ?_⟩
  rw [heq]; change (((pW + wlen) - _) >>> 4#64).toNat = rB / 16
  rw [BitVec.ushiftRight_eq', show (4#64).toNat = 4 from rfl, BitVec.toNat_ushiftRight, hsub,
    Nat.shiftRight_eq_div_pow]
private theorem vmap_at {cert : List UInt8} {off nVars v : Nat} {tid : BitVec 32} (hv1 : 1 ≤ v)
    (hvLt : v < nVars) (hvtEq : (auxRd32 cert (off + 4 * (1 + v))).toNat = tid.toNat) :
    ((auxVmapTids (cert.drop off) 1 (nVars - 1)).getD (v - 1) 0).toNat = tid.toNat := by
  unfold auxVmapTids; rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : v - 1 < nVars - 1), Option.map_some, Option.getD_some,
    auxRd32_drop, show 4 * (1 + 1 + (v - 1)) = 4 * (1 + v) by omega,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _), hvtEq]
private theorem lc_hom {d : DagView} {aS tid : Nat} {cv : Int} {asBv : Val i64} (hasEq : asBv.toNat
    = aS) (hcvVal : if asBv = 0#64 then d.nodeSortExt tid = .int ∧ ∀ ival, IsIntHom d ival → ival
    tid = cv else (d.nodeSortExt tid = .int ∧ ∀ ival, IsIntHom d ival → ival tid = cv) ∨
    (d.nodeSortExt tid = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → rval tid = RealField.ofInt cv)) : if aS = 0 then ∀ ival, IsIntHom d
    ival → ival tid = cv else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → dagNval d ival rval tid = RealField.ofInt cv := by
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · have hb0 : asBv = 0#64 := BitVec.eq_of_toNat_eq (by rw [hasEq, has0]; rfl)
    simp only [hb0, ↓reduceIte] at hcvVal; exact hcvVal.2
  · have hbNe : asBv ≠ 0#64 := fun h => has0 (by rw [← hasEq, h]; rfl)
    simp only [hbNe, ↓reduceIte] at hcvVal; intro R _ ival rval hrh
    rcases hcvVal with ⟨hsI, hvI⟩ | ⟨hsR, hvR⟩
    · rw [dagNval_int hsI, hvI ival hrh.1]
    · rw [dagNval_real hsR, hvR R ival rval hrh]
private theorem lm_rel {d : DagView} {nr : NodeRec} {aS tid other : Nat} {sc cv : Int} {nsc :
    BitVec 64} (htL : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hnsc : nsc.toInt = sc * cv) (hswap : (other = nr.a1.toNat ∧ (if aS = 0 then ∀ ival, IsIntHom d
    ival → ival nr.a0.toNat = cv else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat →
    R), IsRealHom d ival rval → dagNval d ival rval nr.a0.toNat = RealField.ofInt cv)) ∨ (other =
    nr.a0.toNat ∧ (if aS = 0 then ∀ ival, IsIntHom d ival → ival nr.a1.toNat = cv else ∀ (R : Type)
    [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval → dagNval d ival rval
    nr.a1.toNat = RealField.ofInt cv))) (hop0 : aS = 0 → nr.op = NodeOp.intMul.toUInt16) (hop1 : aS
    ≠ 0 → (d.nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧ d.nodeSortExt nr.a0.toNat =
    .int ∧ d.nodeSortExt nr.a1.toNat = .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op =
    NodeOp.realMul.toUInt16 ∧ d.nodeSortExt nr.a0.toNat = .real ∧ d.nodeSortExt nr.a1.toNat =
    .real)) : if aS = 0 then ∀ ival, IsIntHom d ival → nsc.toInt * ival other = sc * ival tid else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
    RealField.ofInt nsc.toInt * dagNval d ival rval other = RealField.ofInt sc * dagNval d ival
    rval tid := by
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · intro ival hih; rw [hnsc, (hih.2 tid htL nr hnr).2.2.2.1 har2 (hop0 has0)]
    rcases hswap with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
    · simp only [has0, ↓reduceIte] at hc0; rw [hc0 ival hih, Int.mul_assoc]
    · simp only [has0, ↓reduceIte] at hc1
      rw [hc1 ival hih, Int.mul_comm (ival nr.a0.toNat), Int.mul_assoc]
  · intro R _ ival rval hrh; rw [hnsc, RealField.ofInt_mul]
    have hmulN : dagNval d ival rval tid = dagNval d ival rval nr.a0.toNat * dagNval d ival rval
      nr.a1.toNat := by
      rcases hop1 has0 with ⟨htI, hoI, h0I, h1I⟩ | ⟨htR, hoR, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.2.2.1
          har2 hoI, RealField.ofInt_mul]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr
          hnr).2.2.2.2.1 har2 hoR]
    rw [hmulN]
    rcases hswap with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
    · simp only [has0, ↓reduceIte] at hc0; rw [hc0 R ival rval hrh, Lean.Grind.Semiring.mul_assoc]
    · simp only [has0, ↓reduceIte] at hc1
      rw [hc1 R ival rval hrh, Lean.Grind.CommSemiring.mul_comm (dagNval d ival rval nr.a0.toNat),
        Lean.Grind.Semiring.mul_assoc]
private theorem wp_vloop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} (hAux32 : Γ.Has
    "cpc_aux_rd32" cpcAuxRd32Spec) {d : DagView} {p0 pC pW pS vmP nvMask sc : Val i64} {tid : Val
    i32} {in0 cert : List UInt8} {st : CpcState} {vmT : List UInt32} {rT : Nat} {scale : Int}
    {nVars aS rB auxVmapOff sp1 : Nat} {aW0 aW sW : List (BitVec 64)} {F : Mem 64 → Prop} {h1 h2 h3
    h4 : _} {eAfter : Tup Val [i32, i64] → Expr Val Cont [i64]} (hnvPos : 0 < nVars) (hnvMask :
    nvMask.toNat = nVars) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hsp1Le : sp1
    ≤ rB / 16) (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hvmPtr : vmP = pC + BitVec.ofNat 64
    auxVmapOff) (hvmBnd : auxVmapOff + 4 * (1 + nVars) ≤ cert.length) (hvmapDef : vmT = auxVmapTids
    (cert.drop auxVmapOff) 1 (nVars - 1)) (hscrFit : pS.toNat + 8 * nVars < 2 ^ 64) (hscLo :
    -0x10000000000000 < sc.toInt) (hscHi : sc.toInt < 0x10000000000000) (hmL : LMem p0 pC pW pS in0
    cert st nVars rB aW sW F ml) (haccB : LBnd aW nVars) (hstkK1 : LStk d sW aS sp1) (hpop : LPop d
    vmT rT scale aS aW0 aW sW sp1 tid.toNat sc.toInt) (hret0 : Q (0#64, ()) ml) (hAfter : ∀ (mv :
    Val i32) (mlV : Mem 64), ((mv = 0#32 ∧ ml = mlV) ∨ (mv = 1#32 ∧ LState d p0 pC pW pS in0 cert
    st vmT rT scale nVars aS rB aW0 F sp1 mlV)) → ∀ v : Val i64, wp Γ Q X (eAfter (mv, v, ())) mlV)
    : wp Γ Q X (.group (sig := [[i32, i64]]) (fun Jv => .cons (fun p => .let_ (Op.mk (.cmp .ult i64
    .bool h1) (Arg.var p.2.1, Arg.var nvMask, ())) fun cLt => .jnz (Arg.var cLt.1) (.group (sig :=
    [[i32, i64]]) (fun _ => .cons (fun q => .jump Jv.1 (Arg.var q.1, Arg.var q.2.1, ())) .nil) fun
    Jv1 => .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var p.2.1, ())) fun vp1 => .let_ (Op.mk (.shl
    i64) (Arg.var vp1.1, Arg.imm 2, ())) fun voff => .call (as := [i64, i64]) (bs := [i64])
    "cpc_aux_rd32" (Arg.var vmP, Arg.var voff.1, ()) fun vt => .let_ (Op.mk (.zext 32 64) (Arg.var
    tid, ())) fun tidZ => .let_ (Op.mk (.cmp .eq i64 .bool h2) (Arg.var vt.1, Arg.var tidZ.1, ()))
    fun ceq => .jnz (Arg.var ceq.1) (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8, ())) fun
    ao0 => .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao0.1, ())) fun ap0 => .load i64 (Arg.var
    ap0.1) fun av => .let_ (Op.mk (.add i64) (Arg.var av, Arg.var sc, ())) fun nv => .let_ (Op.mk
    (.neg i64) (Arg.imm 4503599627370496, ())) fun nlim => .let_ (Op.mk (.cmp .sle i64 .bool h3)
    (Arg.var nv.1, Arg.var nlim.1, ())) fun clo => .jnz (Arg.var clo.1) (.ret (Arg.imm 0, ()))
    (.let_ (Op.mk (.cmp .sge i64 .bool h4) (Arg.var nv.1, Arg.imm 4503599627370496, ())) fun chi =>
    .jnz (Arg.var chi.1) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8,
    ())) fun ao1 => .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao1.1, ())) fun ap1 => .store
    (Arg.var nv.1) (Arg.var ap1.1) (.jump Jv1.1 (Arg.imm 1, Arg.var nvMask, ()))))) (.let_ (Op.mk
    (.add i64) (Arg.var p.2.1, Arg.imm 1, ())) fun vnxt => .jump Jv1.1 (Arg.var p.1, Arg.var
    vnxt.1, ()))) (eAfter p)) .nil) (fun Jv => .jump Jv.1 (Arg.imm 0, Arg.imm 1, ()))) ml := by
  rcases rot_views hmL with ⟨_, hmAccL, hmCertL, _⟩
  refine wp_loop_inv (ts := [i32, i64]) (fun (mv, v, ()) mlV => (mv = 0#32 ∧ 1 ≤ v.toNat ∧ v.toNat
    ≤ nVars ∧ ml = mlV) ∨ (mv = 1#32 ∧ v.toNat = nVars ∧ LState d p0 pC pW pS in0 cert st vmT rT
    scale nVars aS rB aW0 F sp1 mlV)) (fun (_, v, ()) _ => nVars - v.toNat)
    (fun Jv hJv => by c0_hstraight; exact hJv _ ml (Or.inl ⟨rfl, by decide, hnvPos, rfl⟩)) (fun Jv
    ⟨mv, v, ⟨⟩⟩ mlV hinvV ihV => ?_)
  try dsimp only [Blocks.get]; c0_hstraight; refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => ?_)
  · have hvLt : v.toNat < nVars := by
      dsimp only [Arg.val] at hvLtB
      rw [BitVec.ult, decide_eq_true_eq, hnvMask] at hvLtB; exact hvLtB
    rcases hinvV with ⟨rfl, hv1, _, rfl⟩ | ⟨_, hvEq, _⟩
    · refine wp_join_grp (fun xs m' => Jv xs m') (fun _ _ h => h) fun _ hJv1 => ?_
      have hoffEq := bv64_shl2_one_add (v := v) (by omega); c0_hstraight
      refine wp_aux32 hAux32 auxVmapOff hmCertL hvmPtr hcertFit
        (by dsimp only [Arg.val]; rw [hoffEq]; omega) ?_
      c0_hstraight; refine wp_jnz_split' (fun hvtEqB => ?_) (fun _ => ?_)
      · c0_hstraight; refine wp_ld_u64 pS v.toNat (by omega) hmAccL
          (by dsimp only [Arg.val]; rw [mul8_ofNat (by omega)]) ?_
        c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hnvLoB => ?_)
        c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hnvHiB => ?_)
        c0_hstraight; refine wp_st_u64 pS v.toNat (by omega) hmAccL
          (by dsimp only [Arg.val]; rw [mul8_ofNat (by omega)]) fun mV' hmAcc' => ?_
        dsimp only [Arg.val] at hmAcc'; c0_hstraight
        apply hJv1; refine ihV _ mV' (by dsimp only; rw [hnvMask]; omega) (Or.inr ⟨rfl, hnvMask,
          ?_⟩)
        have hvmAt : (vmT.getD (v.toNat - 1) 0).toNat = tid.toNat := by
          rw [hvmapDef]; apply vmap_at hv1 hvLt
          dsimp only [Arg.val] at hvtEqB; rw [hoffEq] at hvtEqB
          have h1 := congrArg BitVec.toNat (of_decide_eq_true hvtEqB)
          rwa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans tid.isLt (by decide))] at h1
        have havB := haccB v.toNat hvLt
        exact lstate_var hsp1Le haL hsL hv1 hvLt hvmAt (add_i64_exact (by omega) (by omega))
          (gt_neg52 hnvLoB) (lt_pos52 hnvHiB) (rot_acc_mem hmAcc') haccB hstkK1 hpop
      · have hv1' : (v + (1 : Val i64)).toNat = v.toNat + 1 := by bv_omega
        c0_hstraight; exact hJv1 _ ml (ihV _ ml (by dsimp only; rw [hv1']; omega)
          (Or.inl ⟨rfl, by rw [hv1']; omega, by rw [hv1']; omega, rfl⟩))
    · omega
  · rcases hinvV with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, hS⟩
    · exact hAfter 0#32 ml (Or.inl ⟨rfl, rfl⟩) v
    · exact hAfter 1#32 mlV (Or.inr ⟨rfl, hS⟩) v
private theorem wp_st_a0 {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} {p0 pC sB rsP nrAddr
    idx : Val i64} {in0 cert : List UInt8} {sW : List (BitVec 64)} {Rin0 Rstk : Mem 64 → Prop} {nid
    : Nat} {eSc : Tup Val [i64] → Expr Val Cont [i64]} (hdag : RawDagFramed true p0 in0 pC cert)
    (hnid : nid < rawNodeBound true in0 cert) (haddr : nrAddr = rawNodeAddr p0 pC in0 cert nid)
    (hsPE : rsP = sB) (hidxLt : 2 * idx.toNat + 1 < sW.length) (hoffOk : 16 * idx.toNat + 8 < 2 ^
    64) (hmIn0 : (bytes p0 in0 ⋆ bytes pC cert ⋆ Rin0) ml) (hmStk : (array (t := i64) sB sW ⋆ Rstk)
    ml) (hSc : ∀ (addr1 : Val i64) (m1 : Mem 64), addr1 = sB + BitVec.ofNat 64 (8 * (2 * idx.toNat
    + 1)) → (array (t := i64) sB (sW.set (2 * idx.toNat) (BitVec.setWidth 64 (rawNodeRec in0 cert
    nid).a0)) ⋆ Rstk) m1 → wp Γ Q X (eSc (addr1, ())) m1) : wp Γ Q X (.let_ (Op.mk (.shl i64)
    (Arg.var idx, Arg.imm 1, ())) fun p0 => .let_ (Op.mk (.mul i64) (Arg.var p0.1, Arg.imm 8, ()))
    fun p1 => .let_ (Op.mk (.add i64) (Arg.var rsP, Arg.var p1.1, ())) fun addr0 => .load i32
    (Arg.var nrAddr) fun ld => .let_ (Op.mk (.zext 32 64) (Arg.var ld, ())) fun z => .store
    (Arg.var z.1) (Arg.var addr0.1) (.let_ (Op.mk (.shl i64) (Arg.var idx, Arg.imm 1, ())) fun q0
    => .let_ (Op.mk (.add i64) (Arg.var q0.1, Arg.imm 1, ())) fun q1 => .let_ (Op.mk (.mul i64)
    (Arg.var q1.1, Arg.imm 8, ())) fun q2 => .let_ (Op.mk (.add i64) (Arg.var rsP, Arg.var q2.1,
    ())) fun addr1 => eSc addr1)) ml := by
  c0_hstraight; refine wp_load_nr_a0 hdag hmIn0 hnid haddr ?_; c0_hstraight
  refine wp_st_u64 sB (2 * idx.toNat) (by omega) hmStk
    (by dsimp only [Arg.val]; rw [hsPE]; exact congrArg (sB + ·) (stk_off_even (by omega))) fun m1
    hm1 => ?_
  dsimp only [Arg.val] at hm1; c0_hstraight
  exact hSc _ m1 (by rw [hsPE]; exact congrArg (sB + ·) (stk_off_odd hoffOk)) hm1
section LinAccNodeHelpers
variable {wfMode : WfMode} {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
  UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array
  ValidNodeInfo} {st : CpcState} {vmT : List UInt32} {rT nVars aS rB sp1 tid : Nat} {scale : Int}
  {aW0 aW sW : List (BitVec 64)} {F : Mem 64 → Prop}
private theorem op_of_dec {op1 op2 : NodeOp} {k1 k2 : BitVec 32} {nr : NodeRec} {uiBv : Val i32}
    (hf : ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = nr.op.toNat)
    (h : (((rawNodeRec in0 cert tid).op_ar &&& 65535) == (if uiBv = 1#32 then k1 else k2)) = true)
    (hk1 : k1.toNat = op1.toUInt16.toNat) (hk2 : k2.toNat = op2.toUInt16.toNat) :
    nr.op = if uiBv = 1#32 then op1.toUInt16 else op2.toUInt16 := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true h)
  change ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = _ at h1; rw [hf] at h1
  by_cases hb : uiBv = 1#32 <;> simp only [hb, ↓reduceIte] at h1 ⊢
  · rw [hk1] at h1; exact UInt16.toNat_inj.mp h1
  · rw [hk2] at h1; exact UInt16.toNat_inj.mp h1
private theorem lstate_const {mZ : Mem 64} {sc cenc penc : Val i64} {asBv : Val i64} (hnvPos : 0 <
    nVars) (hsp1Le : sp1 ≤ rB / 16) (hasEq : asBv.toNat = aS) (haL : aW.length = nVars) (hsL :
    sW.length = 2 * (rB / 16)) (hshLt : (cenc >>> 1).toNat < 0x20000000000000) (hpshLt : (penc >>>
    1).toNat < 0x20000000000000) (hpLo : -0x10000000000000 < ((penc >>> (1 : Nat)).toNat : Int) -
    0x10000000000000) (_hpHi : ((penc >>> (1 : Nat)).toNat : Int) - 0x10000000000000 <
    0x10000000000000) (hpMul : ((penc >>> (1 : Nat)).toNat : Int) - 0x10000000000000 = sc.toInt *
    ((cenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt) (hnvLoB :
    BitVec.sle (aW.getD 0 0#64 + ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val
    i64))) (-4503599627370496#64) = false) (hnvHiB : BitVec.sle 4503599627370496#64 (aW.getD 0 0#64
    + ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))) = false) (hmZ : LMem
    p0 pC pW pS in0 cert st nVars rB (aW.set 0 (aW.getD 0 0#64 + ((penc >>> (OfNat.ofNat 1 : Val
    i64)) - (4503599627370496 : Val i64)))) sW F mZ) (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩
    sW aS sp1) (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) (hcvVal : let cv :
    Int := ((cenc >>> 1).toNat : Int) - 0x10000000000000; if asBv = 0#64 then (⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → ival tid = cv else ((⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → ival tid = cv) ∨ ((⟨p, c⟩ :
    DagView).nodeSortExt tid = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat →
    R), IsRealHom ⟨p, c⟩ ival rval → rval tid = RealField.ofInt cv)) : LState ⟨p, c⟩ p0 pC pW pS
    in0 cert st vmT rT scale nVars aS rB aW0 F sp1 mZ := by
  let cv : Int := ((cenc >>> 1).toNat : Int) - 0x10000000000000
  have hprodBv : ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt =
    sc.toInt * cv := by
    change ((penc >>> (1 : Nat)) - 0x10000000000000#64).toInt = _
    rw [sub_off_i64 hpshLt, hpMul]; exact congrArg (sc.toInt * ·) (sub_off_i64 hshLt)
  have h1 : ((penc >>> (1 : Nat)).toNat : Int) - 0x10000000000000 = sc.toInt * cv := by
    rw [hpMul]; exact congrArg (sc.toInt * ·) (sub_off_i64 hshLt)
  have ha0B := haccB 0 hnvPos; have _ := _hpHi; exact lstate_zero hnvPos hsp1Le haL hsL
    (by rw [add_i64_exact (by rw [hprodBv]; omega) (by rw [hprodBv]; omega), hprodBv]) (gt_neg52
    hnvLoB) (lt_pos52 hnvHiB) hmZ haccB hstkK1 hpop (lc_hom hasEq hcvVal)
private theorem lstate_bin {m4 : Mem 64} {nr : NodeRec} {uiBv : Val i32} {sc sc1 : BitVec 64}
    (isSub : Bool) (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) (htL : tid < (⟨p,
    c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) (har2 : nr.ar =
    .inline2) (hui : (uiBv = 1#32 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .int) ∨ (uiBv = 0#32 ∧ aS
    ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real)) (hopB : (((rawNodeRec in0 cert tid).op_ar
    &&& 65535) == (if uiBv = 1#32 then BitVec.ofNat 32 (if isSub then 35 else 34) else BitVec.ofNat
    32 (if isSub then 54 else 53))) = true) (hsc1 : sc1.toInt = if isSub then -sc.toInt else
    sc.toInt) (hsp2Le : sp1 + 2 ≤ rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB /
    16)) (hm4 : LMem p0 pC pW pS in0 cert st nVars rB aW ((((sW.set (2 * sp1) (BitVec.setWidth 64
    (rawNodeRec in0 cert tid).a0)).set (2 * sp1 + 1) sc).set (2 * (sp1 + 1)) (BitVec.setWidth 64
    (rawNodeRec in0 cert tid).a1)).set (2 * (sp1 + 1) + 1) sc1) F m4) (haccB : LBnd aW nVars)
    (hstkK1 : LStk ⟨p, c⟩ sW aS sp1) (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid
    sc.toInt) : LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 F (sp1 + 2) m4
    := by
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  have hfNr := raw_opar_nat hctx htL hnr
  have ha0Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0).toNat = nr.a0.toNat := by
    rw [hfNr.1, zext32_toNat]; rfl
  have ha1Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a1).toNat = nr.a1.toNat := by
    rw [hfNr.2.1, zext32_toNat]; rfl
  have htyp2 : ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = (if isSub then NodeOp.intSub
    else NodeOp.intAdd).toUInt16 ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧ (⟨p, c⟩ :
    DagView).nodeSortExt nr.a1.toNat = .int) ∨ (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real
    ∧ nr.op = (if isSub then NodeOp.realSub else NodeOp.realAdd).toUInt16 ∧ (⟨p, c⟩ :
    DagView).nodeSortExt nr.a0.toNat = .real ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .real)
    := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopB ⊢
    · have ho := op_of_dec (op1 := .intAdd) (op2 := .realAdd) hfNr.2.2.1 hopB rfl rfl
      rcases hui with ⟨rfl, htI⟩ | ⟨rfl, hasNe, htR⟩
      · simp only [↓reduceIte] at ho; exact Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inl ho)⟩
      · simp only [show (0#32 = 1#32) ↔ False by decide, ↓reduceIte] at ho
        exact Or.inr ⟨hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inl ho)⟩
    · have ho := op_of_dec (op1 := .intSub) (op2 := .realSub) hfNr.2.2.1 hopB rfl rfl
      rcases hui with ⟨rfl, htI⟩ | ⟨rfl, hasNe, htR⟩
      · simp only [↓reduceIte] at ho
        exact Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inr (Or.inl ho))⟩
      · simp only [show (0#32 = 1#32) ↔ False by decide, ↓reduceIte] at ho
        exact Or.inr ⟨hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inr (Or.inl ho))⟩
  have hchLt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes
    := by
    rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
    · rcases htyp2 with ⟨_, ho, _⟩ | ⟨_, _, ho, _⟩
      · cases isSub <;> (rw [ho] at hbad; exact absurd hbad (by decide))
      · cases isSub <;> (rw [ho] at hbad; exact absurd hbad (by decide))
    · exact ⟨Nat.lt_trans h0 htL, Nat.lt_trans h1 htL⟩
  refine lstate_push2 hsp2Le haL hsL hm4 haccB hstkK1
    (by rw [ha0Z]; refine ⟨hchLt.1, ?_⟩; rcases htyp2 with ⟨_, _, h0I, _⟩ | ⟨hasNe, _, _, h0R, _⟩
        · by_cases has0 : aS = 0 <;> simp [has0, h0I]
        · simp [hasNe, h0R])
    (by rw [ha1Z]; refine ⟨hchLt.2, ?_⟩; rcases htyp2 with ⟨_, _, _, h1I⟩ | ⟨hasNe, _, _, _, h1R⟩
        · by_cases has0 : aS = 0 <;> simp [has0, h1I]
        · simp [hasNe, h1R]) hpop ?_
  rw [ha0Z, ha1Z, hsc1]
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at htyp2 ⊢
  · by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival hih; rcases htyp2 with ⟨_, ho, _⟩ | ⟨hne, _⟩
      · rw [(hih.2 tid htL nr hnr).2.1 har2 ho, Int.mul_add]
      · exact absurd has0 hne
    · intro R _ ival rval hrh; rw [← Lean.Grind.Semiring.left_distrib]; congr 1
      rcases htyp2 with ⟨htI, ho, h0I, h1I⟩ | ⟨_, htR, ho, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.1 har2
          ho, RealField.ofInt_add]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr hnr).2.2.1
          har2 ho]
  · by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival hih; rcases htyp2 with ⟨_, ho, _⟩ | ⟨hne, _⟩
      · rw [(hih.2 tid htL nr hnr).2.2.1 har2 ho, Int.mul_sub, Int.neg_mul, Int.sub_eq_add_neg]
      · exact absurd has0 hne
    · intro R _ ival rval hrh
      rw [RealField.ofInt_neg, Lean.Grind.Ring.neg_mul, ← Lean.Grind.Ring.mul_neg, ←
        Lean.Grind.Semiring.left_distrib, ← Lean.Grind.AddCommGroup.sub_eq_add_neg]; congr 1
      rcases htyp2 with ⟨htI, ho, h0I, h1I⟩ | ⟨_, htR, ho, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.2.1 har2
          ho, RealField.ofInt_sub]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr hnr).2.2.2.1
          har2 ho]
private theorem lstate_unary {m2 : Mem 64} {nr : NodeRec} {sc sc0 : BitVec 64} (isToReal : Bool)
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) (htL : tid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) (har1 : nr.ar = .inline1)
    (hsp1Lt : sp1 < rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm2 :
    LMem p0 pC pW pS in0 cert st nVars rB aW ((sW.set (2 * sp1) (BitVec.setWidth 64 (rawNodeRec in0
    cert tid).a0)).set (2 * sp1 + 1) sc0) F m2) (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS
    sp1) (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) (hmode : if isToReal then
    aS ≠ 0 ∧ nr.op = NodeOp.toReal.toUInt16 ∧ sc0 = sc else sc0.toInt = -sc.toInt ∧ (((⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intNegOp.toUInt16) ∨ (aS ≠ 0 ∧ (⟨p, c⟩ :
    DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realNegOp.toUInt16))) : LState ⟨p, c⟩ p0 pC
    pW pS in0 cert st vmT rT scale nVars aS rB aW0 F (sp1 + 1) m2 := by
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  have hfNr := raw_opar_nat hctx htL hnr
  have ha0Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0).toNat = nr.a0.toNat := by
    rw [hfNr.1, zext32_toNat]; rfl
  have ha0Lt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans
    ((hbNr.2.2.2.2.2.2.2.2.2.2.2.1 har1).1) htL
  cases isToReal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmode
  · rcases hmode with ⟨hsc0, hopNeg⟩
    refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha0Z]; refine ⟨ha0Lt, ?_⟩
          rcases hopNeg with ⟨_, ho⟩ | ⟨hasNe, _, ho⟩
          · have h0I := (htNr.2.1 har1).2.1 ho; by_cases has0 : aS = 0 <;> simp [has0, h0I]
          · simp [hasNe, (htNr.2.1 har1).2.2 ho]) hpop ?_
    rw [ha0Z, hsc0]
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro ival hih; rcases hopNeg with ⟨_, ho⟩ | ⟨hne, _⟩
      · rw [(hih.2 tid htL nr hnr).1 har1 ho, Int.neg_mul, Int.mul_neg]
      · exact absurd has0 hne
    · intro R _ ival rval hrh
      rw [RealField.ofInt_neg, Lean.Grind.Ring.neg_mul, ← Lean.Grind.Ring.mul_neg]; congr 1
      rcases hopNeg with ⟨htI, ho⟩ | ⟨_, htR, ho⟩
      · rw [dagNval_int htI, dagNval_int ((htNr.2.1 har1).2.1 ho), (hrh.1.2 tid htL nr hnr).1 har1
          ho, RealField.ofInt_neg]
      · rw [dagNval_real htR, dagNval_real ((htNr.2.1 har1).2.2 ho), (hrh.2.2 tid htL nr hnr).2.1
          har1 ho]
  · rcases hmode with ⟨hasNe, hopTR, rfl⟩
    have htrSort := (htNr.2.1 har1).1 hopTR; refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha0Z]; exact ⟨ha0Lt, by simp only [hasNe, ↓reduceIte]; exact Or.inl htrSort.2⟩) hpop
      ?_
    rw [ha0Z]; simp only [hasNe, ↓reduceIte]; intro R _ ival rval hrh
    rw [dagNval_int htrSort.2, dagNval_real htrSort.1, (hrh.2.2 tid htL nr hnr).1 har1 hopTR]
private theorem lstate_mul {m2 : Mem 64} {nr : NodeRec} {uiBv : Val i32}
    {sc cX nenc : Val i64} {asBv : Val i64} (isC1 : Bool)
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htL : tid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr)
    (har2 : nr.ar = .inline2) (hasEq : asBv.toNat = aS)
    (hopMul : (uiBv = 1#32 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op =
      NodeOp.intMul.toUInt16 ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧ (⟨p, c⟩ :
      DagView).nodeSortExt nr.a1.toNat = .int) ∨ (uiBv = 0#32 ∧ aS ≠ 0 ∧ (⟨p, c⟩ :
      DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧ (⟨p, c⟩ :
      DagView).nodeSortExt nr.a0.toNat = .real ∧ (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat =
      .real))
    (hchLt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hcSh : (cX >>> 1).toNat < 0x20000000000000) (hnSh : (nenc >>> 1).toNat < 0x20000000000000)
    (hnMul : ((nenc >>> 1).toNat : Int) - 0x10000000000000 = sc.toInt * ((cX >>> (OfNat.ofNat 1 :
      Val i64)) - (4503599627370496 : Val i64)).toInt)
    (hcV : let ch := if isC1 then nr.a1.toNat else nr.a0.toNat
      let cv : Int := ((cX >>> 1).toNat : Int) - 0x10000000000000
      if asBv = 0#64 then (⟨p, c⟩ : DagView).nodeSortExt ch = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival →
        ival ch = cv
      else ((⟨p, c⟩ : DagView).nodeSortExt ch = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → ival ch = cv)
        ∨ ((⟨p, c⟩ : DagView).nodeSortExt ch = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat →
        Int) (rval : Nat → R), IsRealHom ⟨p, c⟩ ival rval → rval ch = RealField.ofInt cv))
    (hsp1Lt : sp1 < rB / 16) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16))
    (hm2 : LMem p0 pC pW pS in0 cert st nVars rB aW ((sW.set (2 * sp1) (BitVec.setWidth 64 (if isC1
      then (rawNodeRec in0 cert tid).a0 else (rawNodeRec in0 cert tid).a1))).set (2 * sp1 + 1)
      ((nenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))) F m2)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT
      rT scale nVars aS rB aW0 F (sp1 + 1) m2 := by
  have hfNr := raw_opar_nat hctx htL hnr
  have ha0Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0).toNat = nr.a0.toNat := by
    rw [hfNr.1, zext32_toNat]; rfl
  have ha1Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a1).toNat = nr.a1.toNat := by
    rw [hfNr.2.1, zext32_toNat]; rfl
  have hnscEq : ((nenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt =
    sc.toInt * (((cX >>> 1).toNat : Int) - 0x10000000000000) := by
    change ((nenc >>> (1 : Nat)) - 0x10000000000000#64).toInt = _
    rw [sub_off_i64 hnSh, hnMul]; exact congrArg (sc.toInt * ·) (sub_off_i64 hcSh)
  have hop0 : aS = 0 → nr.op = NodeOp.intMul.toUInt16 := fun has0 => by
    rcases hopMul with ⟨_, _, ho, _⟩ | ⟨_, hne, _⟩
    · exact ho
    · exact absurd has0 hne
  have hop1 : aS ≠ 0 →
      ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int) ∨
      ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .real ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .real) := fun _ => by
    rcases hopMul with ⟨_, htI, ho, h01⟩ | ⟨_, _, htR, ho, h01⟩
    · exact Or.inl ⟨htI, ho, h01⟩
    · exact Or.inr ⟨htR, ho, h01⟩
  cases isC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcV hm2
  · refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha1Z]; refine ⟨hchLt.2, ?_⟩
          rcases hopMul with ⟨_, _, _, _, h1I⟩ | ⟨_, hasNe, _, _, _, h1R⟩
          · by_cases has0 : aS = 0 <;> simp [has0, h1I]
          · simp [hasNe, h1R]) hpop ?_
    rw [ha1Z]; exact lm_rel htL hnr har2 hnscEq (Or.inl ⟨rfl, lc_hom hasEq hcV⟩) hop0 hop1
  · refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha0Z]; refine ⟨hchLt.1, ?_⟩
          rcases hopMul with ⟨_, _, _, h0I, _⟩ | ⟨_, hasNe, _, _, h0R, _⟩
          · by_cases has0 : aS = 0 <;> simp [has0, h0I]
          · simp [hasNe, h0R]) hpop ?_
    rw [ha0Z]; exact lm_rel htL hnr har2 hnscEq (Or.inr ⟨rfl, lc_hom hasEq hcV⟩) hop0 hop1
private theorem wp_ploop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) {rsP nrAddr pbase sp1Bv sc : Val i64} {nr : NodeRec} {h1 : _} {Js3 :
    Cont [i64]} (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) (htL : tid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) (hnbEq : rawNodeBound true
    in0 cert = (⟨p, c⟩ : DagView).nNodes) (haddr : nrAddr = rawNodeAddr p0 pC in0 cert tid) (hpbase
    : pbase = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid)) p0 pC in0 cert)
    (hsPE : rsP = pS + BitVec.ofNat 64 (8 * nVars)) (hstkFit : (pS + BitVec.ofNat 64 (8 *
    nVars)).toNat + rB < 2 ^ 64) (harP : nr.ar = .pooled) (ha1Ge2 : 2 ≤ nr.a1.toNat) (hpb :
    nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode tid).size) (hpoolChLt : ∀ j <
    nr.a1.toNat, ∀ (h : nr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode tid).size), (((⟨p, c⟩ :
    DagView).poolForNode tid)[nr.a0.toNat + j]'h).toNat < tid) (hspPLe : sp1Bv.toNat + nr.a1.toNat
    ≤ rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hmL : LMem p0 pC pW pS
    in0 cert st nVars rB aW sW F ml) (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS
    sp1Bv.toNat) (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1Bv.toNat tid sc.toInt) (hopCase :
    (aS = 0 → nr.op = NodeOp.intAdd.toUInt16) ∧ (aS ≠ 0 → ((⟨p, c⟩ : DagView).nodeSortExt tid =
    .int ∧ nr.op = NodeOp.intAdd.toUInt16) ∨ ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op =
    NodeOp.realAdd.toUInt16))) (hJs3 : ∀ x m', LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale
    nVars aS rB aW0 F x.toNat m' → Js3 (x, ()) m') : wp Γ Q X (.group (sig := [[i64, i32]]) (fun Jk
    => .cons (fun q => .let_ (Op.mk (.add i64) (Arg.var nrAddr, Arg.imm 4, ())) fun pa1 => .load
    i32 (Arg.var pa1.1) fun a1V => .let_ (Op.mk (.cmp .ult i32 .bool h1) (Arg.var q.2.1, Arg.var
    a1V, ())) fun ck => .jnz (Arg.var ck.1) (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 1, ()))
    fun p0 => .let_ (Op.mk (.mul i64) (Arg.var p0.1, Arg.imm 8, ())) fun p1 => .let_ (Op.mk (.add
    i64) (Arg.var rsP, Arg.var p1.1, ())) fun addr0 => .load i32 (Arg.var nrAddr) fun a0V => .let_
    (Op.mk (.zext 32 64) (Arg.var a0V, ())) fun a0Z => .let_ (Op.mk (.zext 32 64) (Arg.var q.2.1,
    ())) fun kZ => .let_ (Op.mk (.add i64) (Arg.var a0Z.1, Arg.var kZ.1, ())) fun idx => .call (as
    := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var pbase, Arg.var idx.1, ()) fun ck32 => .let_
    (Op.mk (.zext 32 64) (Arg.var ck32.1, ())) fun ck64 => .store (Arg.var ck64.1) (Arg.var
    addr0.1) (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 1, ())) fun q0 => .let_ (Op.mk (.add
    i64) (Arg.var q0.1, Arg.imm 1, ())) fun q1 => .let_ (Op.mk (.mul i64) (Arg.var q1.1, Arg.imm 8,
    ())) fun q2 => .let_ (Op.mk (.add i64) (Arg.var rsP, Arg.var q2.1, ())) fun addr1 => .store
    (Arg.var sc) (Arg.var addr1.1) (.let_ (Op.mk (.add i64) (Arg.var q.1, Arg.imm 1, ())) fun spN
    => .let_ (Op.mk (.add i32) (Arg.var q.2.1, Arg.imm 1, ())) fun kN => .jump Jk.1 (Arg.var spN.1,
    Arg.var kN.1, ())))) (.jump Js3 (Arg.var q.1, ()))) .nil) (fun Jk => .jump Jk.1 (Arg.var sp1Bv,
    Arg.imm 0, ()))) ml := by
  let d : DagView := ⟨p, c⟩; let sB := pS + BitVec.ofNat 64 (8 * nVars)
  have hfNr := raw_opar_nat hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  refine wp_loop_inv (ts := [i64, i32])
    (fun (spC, kC, ()) mlK => kC.toNat ≤ nr.a1.toNat ∧ spC.toNat = sp1Bv.toNat + kC.toNat ∧ ∃ stkC
      : List (BitVec 64), stkC.length = 2 * (rB / 16) ∧ LMem p0 pC pW pS in0 cert st nVars rB aW
      stkC F mlK ∧ LStk d stkC aS spC.toNat ∧ stkPairs stkC spC.toNat = stkPairs sW sp1Bv.toNat ++
      ((List.range kC.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat,
      sc.toInt)))
    (fun (_, kC, ()) _ => nr.a1.toNat - kC.toNat)
    (fun Jk hJk => by
      c0_hstraight; refine hJk _ ml ⟨Nat.zero_le _, rfl, sW, hsL, hmL, hstkK1, ?_⟩
      simp only [show (0 : Val i32).toNat = 0 from rfl, List.range_zero, List.map_nil,
        List.append_nil])
    (fun _ ⟨spC, kC, ⟨⟩⟩ mlK ⟨hkLe, hspCEq, stkC, hsCL, hmC, hstkCK, hstkCP⟩ ihK => ?_)
  try dsimp only [Blocks.get]
  rcases rot_views hmC with ⟨hmStkK, _, _, hmDK⟩
  c0_hstraight; refine wp_load_nr_a1 hctx.1 hmDK (nid := tid) (by rw [hnbEq]; exact htL)
    (by dsimp only [Arg.val]; rw [haddr]; rfl) ?_
  c0_hstraight; refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => ?_)
  · have hkLt : kC.toNat < nr.a1.toNat := by
      dsimp only [Arg.val] at hkLtB
      rw [hfNr.2.1, BitVec.ult, decide_eq_true_eq, UInt32.toNat_toBitVec] at hkLtB; exact hkLtB
    c0_hstraight; refine wp_load_nr_a0 hctx.1 hmDK (nid := tid) (by rw [hnbEq]; exact htL) haddr ?_
    have ha0kEq : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0 + BitVec.setWidth 64 kC).toNat =
      nr.a0.toNat + kC.toNat := by
      have := nr.a0.toNat_lt; have := kC.isLt
      rw [hfNr.1, BitVec.toNat_add, zext32_toNat, zext32_toNat, UInt32.toNat_toBitVec,
        Nat.mod_eq_of_lt (by omega)]
    c0_hstraight; refine wp_pool_u32 (nid := tid) hRd32 hctx hmDK hpbase
      (by dsimp only [Arg.val]; rw [ha0kEq]; omega) ?_
    c0_hstraight
    refine wp_st_u64 sB (2 * spC.toNat) (by omega) hmStkK (stk_addr_even hsPE (by omega)) fun mK1
      hmK1 => ?_
    dsimp only [Arg.val] at hmK1; c0_hstraight
    refine wp_st_u64 sB (2 * spC.toNat + 1) (by rw [List.length_set]; omega) hmK1 (stk_addr_odd
      hsPE (by omega)) fun mK2 hmK2 => ?_
    dsimp only [Arg.val] at hmK2; rw [ha0kEq] at hmK2
    have hspCN : (spC + (1 : Val i64)).toNat = spC.toNat + 1 := by bv_omega
    have hkCN : (kC + (1 : Val i32)).toNat = kC.toNat + 1 := by
      have := nr.a1.toNat_lt; change (kC + 1#32).toNat = _
      rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0_hstraight; refine ihK _ mK2 (by dsimp only; rw [hkCN]; omega)
      ⟨by rw [hkCN]; omega, by rw [hspCN, hkCN]; omega, _,
        by rw [List.length_set, List.length_set, hsCL], rot_stk_mem hmK2, ?_, ?_⟩
    · intro i hi; rw [hspCN] at hi
      by_cases his : i < spC.toNat
      · rw [gd_ne _ _ _ _ _ (by omega), gd_ne _ _ _ _ _ (by omega)]; exact hstkCK i his
      · have hiE : i = spC.toNat := by omega
        subst hiE; unfold LSort; rw [gd_ne _ _ _ _ _ (by omega), gd_eq _ _ _ _ (by omega)]
        let ck := (d.poolForNode tid).getD (nr.a0.toNat + kC.toNat) 0
        rw [zext32_toNat, UInt32.toNat_toBitVec]
        have hltP : nr.a0.toNat + kC.toNat < (d.poolForNode tid).size := by
          change nr.a0.toNat + kC.toNat < ((⟨p, c⟩ : DagView).poolForNode tid).size; omega
        have hgetP : (d.poolForNode tid)[nr.a0.toNat + kC.toNat]? = some ck := by
          dsimp only [ck]; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltP]; rfl
        have h2 : (d.poolForNode tid)[nr.a0.toNat + kC.toNat] = ck := Option.some.inj
          ((Array.getElem?_eq_getElem hltP).symm.trans hgetP)
        refine ⟨by change ck.toNat < d.nNodes; rw [← h2]
                   exact Nat.lt_trans (hpoolChLt kC.toNat hkLt hltP) htL, ?_⟩
        by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
        · exact (htNr.2.2.2 harP).1 (hopCase.1 has0) kC.toNat hkLt ck hgetP
        · rcases hopCase.2 has0 with ⟨_, ho⟩ | ⟨_, ho⟩
          · exact Or.inl ((htNr.2.2.2 harP).1 ho kC.toNat hkLt ck hgetP)
          · exact Or.inr ((htNr.2.2.2 harP).2 ho kC.toNat hkLt ck hgetP)
    · rw [hspCN, hkCN, sp_p1 (by omega) hsCL, hstkCP, List.range_succ, List.map_append,
        List.append_assoc]; simp only [List.map_cons, List.map_nil, zext32_toNat,
        UInt32.toNat_toBitVec]; rfl
  · have hkEq : kC.toNat = nr.a1.toNat := by
      dsimp only [Arg.val] at hkGeB
      rw [hfNr.2.1, BitVec.ult, decide_eq_false_iff_not, UInt32.toNat_toBitVec] at hkGeB
      have : ¬ kC.toNat < nr.a1.toNat := hkGeB; omega
    have hspCF : spC.toNat = sp1Bv.toNat + nr.a1.toNat := by rw [hspCEq, hkEq]
    rw [hspCF] at hstkCK hstkCP; rw [hkEq] at hstkCP; c0_hstraight; apply hJs3; rw [hspCF]
    exact lstate_pool htL hnr harP ha1Ge2 hpb hspPLe haL hsCL hmC haccB
      hstkCK hstkCP hpop hopCase.1 fun hasNe => by
        rcases hopCase.2 hasNe with ⟨htI, ho⟩ | ⟨htR, ho⟩
        · exact Or.inl ⟨htI, ho, (htNr.2.2.2 harP).1 ho⟩
        · exact Or.inr ⟨htR, ho, (htNr.2.2.2 harP).2 ho⟩

end LinAccNodeHelpers
theorem cpc_lin_accum_expr_wp (Γ : Env) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hSpack : Γ.Has "cpc_node_spack"
    cpcNodeSpackSpec) (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) (hRd32 : Γ.Has
    "cpc_rd_u32" cpcRdU32Spec) (hMul : Γ.Has "cpc_lin_mul_i64" cpcLinMulI64Spec) (hReadC : Γ.Has
    "cpc_lin_read_const" cpcLinReadConstSpec) : ∀ xs m Q X, cpcLinAccumExprSpec xs m Q X →
    Func.wp Γ cpc_lin_accum_expr_body xs m Q X := by
  rintro ⟨pW, rT, scale, vmP, nvS, pS, ⟨⟩⟩ m Q X ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0,
    cert, p, rom, c, aSr, aSy, aNd, st, vmO, aW0, rB, F, hctx, hwFit, hstEq, hnvPos, hnvLe0, hasLe,
    hrootLt, hrootSort, hvmPtr, hvmBnd, ha0L, ha0B, hscrGe, hscrEnd, hm, hQ⟩
  have hnvLe : (nvS &&& 0xFFFFFFFF#64).toNat ≤ 0x04000001 := Nat.le_trans hnvLe0 (by decide)
  let d : DagView := ⟨p, c⟩; let nVars := (nvS &&& 0xFFFFFFFF#64).toNat
  let aS := (nvS >>> 32).toNat; let auxOff := c.header.layout.auxOff
  let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
  let vmT := auxVmapTids (cert.drop (auxOff + vmO)) 1 (nVars - 1)
  have hret0_init : Q (0#64, ()) m := hQ 0#64 aW0 m (Or.inl rfl) ha0L hm (fun h => absurd h
    (by decide))
  rcases rawDagCtx_bounds hctx with ⟨htotN_lt, hcertFit, hnbEq, haNodesSz, hnodePack⟩
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  have hstIn0 : st.in0_ptr = p0 := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = pC := by rw [hstEq]; rfl
  have hstWlen : st.work_len = workLen := by rw [hstEq]; rfl
  have hmSt : (bytes pW st.toBytes ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆
        region sB rB ⋆ F)) m := by framecalc using hm
  unfold Func.wp cpc_lin_accum_expr_body; refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0_hstraight; refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide)
    st.slice_work_len ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => hret0_init) (fun _ => ?_)
  c0_hstraight; refine wp_jnz_split' (fun _ => hret0_init) (fun hcapGe4B => ?_)
  let rsP : Val i64 := pS + (nvS &&& 4294967295) <<< OfNat.ofNat 3
  rcases l_cap (pW := pW) (wlen := st.work_len) (pS := pS)
    (nvS := nvS) hnvLe (hstWlen ▸ hwFit) (hstWlen ▸ hscrEnd) with
    ⟨hsPE, hsBF, hcVE⟩
  have hcapGe4 : 4 ≤ sCp := by
    have h1 : ¬ (((pW + st.work_len) -
      (pS + ((nvS &&& 4294967295) <<< OfNat.ofNat 3))) >>> OfNat.ofNat 4).toNat < 4 :=
      of_decide_eq_false hcapGe4B
    rw [hcVE] at h1; change 4 ≤ rB / 16; omega
  obtain ⟨stkWs0, hs0L, hmCarved⟩ := carve_stk (m := m) hsBF (by framecalc using hm); clear hmSt hm
  have hret0_state : ∀ {spS : Nat} {mS : Mem 64}, LState d p0 pC pW pS in0 cert st vmT rT.toNat
    scale.toInt nVars aS rB aW0 F spS mS → Q (0#64, ()) mS := by
    rintro spS mS ⟨_, accS, stkS, haccSLen, hstkSLen, hmS, _, _, _⟩; unfold LMem at hmS
    have hr := uncarve_stk (m := mS) hsBF hstkSLen (by framecalc using hmS)
    exact hQ 0#64 accS mS (Or.inl rfl) haccSLen (by framecalc using hr) (fun h => absurd h
      (by decide))
  have hmStk0 : (array (t := i64) sB stkWs0 ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
    array (t := i64) pS aW0 ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m
    := by framecalc using hmCarved
  clear hmCarved; c0_hstraight; refine wp_st_u64 sB 0 (by omega) hmStk0
    (by dsimp only [Arg.val, rsP]; rw [hsPE]; rfl) fun m1 hmStk1 => ?_
  clear hmStk0; dsimp only [Arg.val] at hmStk1; c0_hstraight
  refine wp_st_u64 sB 1 (by rw [List.length_set]; omega) hmStk1
    (by dsimp only [Arg.val, rsP]; rw [hsPE]; rfl) fun m2 hmStk2 => ?_
  clear hmStk1; dsimp only [Arg.val] at hmStk2
  have hmSt2 : (bytes pW st.toBytes ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆
    array (t := i64) sB ((stkWs0.set 0 (BitVec.setWidth 64 rT)).set 1 scale) ⋆ region (sB +
    BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F)) m2 := by framecalc using hmStk2
  clear hmStk2; c0_hstraight; refine wp_load_state_u32 108 hmSt2 (congrArg (_ + ·) rfl) (by decide)
    st.slice_total_nodes ?_; c0_hstraight
  refine wp_loop_inv (ts := [i64, i64]) (fun (sp, _budget, ()) ml => LState d p0 pC pW pS in0 cert
    st vmT rT.toNat scale.toInt nVars aS rB aW0 F sp.toNat ml) (fun (_, budget, ()) _ =>
    budget.toNat) (fun Jw hJw => ?_) (fun _ ⟨sp, budget, ⟨⟩⟩ ml hState ih => ?_)
  · c0_hstraight; exact hJw _ m2 (lstate_init hcapGe4 ha0L hs0L hmSt2 ha0B ⟨hrootLt, hrootSort⟩)
  · try dsimp only [Blocks.get]
    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJexit => ?_)
    · refine wp_join_grp_mem (fun (retV, ()) => retV = if sp = 0#64 then 1#64 else 0#64)
        (fun ⟨retV, ⟨⟩⟩ hretEq => by
          c0_hfast_nobound; subst hretEq; exact lstate_exit hsBF hState hQ)
        (fun _ hJr => ?_)
      c0_hstraight; refine wp_jnz_split' (fun h0 => ?_) (fun hne => ?_)
      · have h1 : sp = 0#64 := of_decide_eq_true h0; c0_hstraight; exact hJr _ (by simp [h1])
      · have h1 : sp ≠ 0#64 := of_decide_eq_false hne; c0_hstraight; exact hJr _ (by simp [h1])
    · c0_hstraight; refine wp_jnz_split' (fun hspPosB => ?_) (fun _ => hJexit () trivial)
      c0_hstraight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => hJexit () trivial)
      have hspPos : 0 < sp.toNat := by
        dsimp only [Arg.val] at hspPosB; simpa [BitVec.ult] using hspPosB
      have hbudPos : 0 < budget.toNat := by
        dsimp only [Arg.val] at hbudPosB; simpa [BitVec.ult] using hbudPosB
      have hret0_L : Q (0#64, ()) ml := hret0_state hState
      rcases hState with ⟨hspLe, aW, sW, haL, hsL, hmL, haccB, hstkK, hcons⟩
      rcases rot_views hmL with ⟨hmStkL, hmAccL, _, hmDL⟩
      let budget1 : Val i64 := budget - 1; let sp1 : Val i64 := sp - 1
      have hspSub1 : (sp - 1).toNat = sp1.toNat := rfl; have hstkCapDef : sCp = rB / 16 := rfl
      have hbud1 : budget1.toNat = budget.toNat - 1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by show 1 ≤ budget.toNat; omega))
      have hsp1 : sp1.toNat = sp.toNat - 1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by show 1 ≤ sp.toNat; omega))
      have hsp1OffOk : 16 * (sp - 1).toNat + 8 < 2 ^ 64 := by
        change 16 * sp1.toNat + 8 < 2 ^ 64; omega
      c0_hstraight; refine wp_ld_u64 sB (2 * sp1.toNat) (by omega) hmStkL (stk_addr_even hsPE
        (by omega)) ?_; c0_hstraight
      refine wp_ld_u64 sB (2 * sp1.toNat + 1) (by omega) hmStkL (stk_addr_odd hsPE hsp1OffOk) ?_
      c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hscLoB => ?_)
      c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hscHiB => ?_)
      let tid64 := sW.getD (2 * sp1.toNat) 0#64; let tid := BitVec.setWidth 32 tid64
      let sc := sW.getD (2 * sp1.toNat + 1) 0#64
      have hscLo : -0x10000000000000 < sc.toInt := gt_neg52 hscLoB
      have hscHi : sc.toInt < 0x10000000000000 := lt_pos52 hscHiB
      have htidK0 := hstkK sp1.toNat (by omega); have htid32 : tid.toNat = tid64.toNat := by
        dsimp only [tid]; rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_trans htidK0.1 (Nat.lt_trans htotN_lt (by decide)))
      have htL : tid.toNat < d.nNodes := by rw [htid32]; exact htidK0.1
      have htS : LSort d aS tid.toNat := by rwa [htid32]
      have hstkK1 : LStk d sW aS sp1.toNat := fun i hi => hstkK i (by omega)
      have hpop := lpop_of_cons (by omega) htid32 hcons; c0_hstraight
      refine wp_vloop hAux32 hnvPos rfl haL hsL (by omega) hcertFit hvmPtr hvmBnd rfl (by omega)
        hscLo hscHi hmL haccB hstkK1 hpop hret0_L fun mv mlV hmvCase _ => ?_
      refine wp_join_grp (fun (sp', ()) m' => LState d p0 pC pW pS in0 cert st vmT rT.toNat
        scale.toInt nVars aS rB aW0 F sp'.toNat m') (fun ⟨sp', ⟨⟩⟩ m' hS => ih (sp', budget1, ())
        m' (by dsimp only; rw [hbud1]; omega) hS) fun _ hJc => ?_
      c0_hstraight; refine wp_jnz_split' (fun hmv0B => ?_) (fun hmvNeB => ?_)
      · cases hmvCase with
        | inr hR => exact absurd ((of_decide_eq_true hmv0B : mv = 0#32).symm.trans hR.1) (by decide)
        | inl hL =>
        rcases hL with ⟨_, rfl⟩
        refine wp_read_const hReadC hctx hmDL hstIn0 hstCert htL
          (by dsimp only [Arg.val]; exact hasLe) fun cenc hcencOk => ?_
        refine wp_fwd_P1 (fun (sp' : Val i64) (m' : Mem 64) => LState d p0 pC pW pS in0 cert st vmT
          rT.toNat scale.toInt nVars aS rB aW0 F sp'.toNat m') (fun sp' m' h => hJc (sp', ()) m' h)
          fun _ hJc1 => ?_
        c0_hstraight; refine wp_jnz_split' (fun hc1B => ?_) (fun _ => ?_)
        · rcases hcencOk (of_decide_eq_true hc1B) with ⟨_, _, hshLt, hcvVal⟩
          c0_hstraight; refine wp_mul_i64 hMul fun penc hpencOk => ?_
          c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hpNe0B => ?_)
          rcases hpencOk (and1_ne0 (of_decide_eq_false hpNe0B)) with ⟨hpLo, hpHi, hpshLt, hpMul⟩
          c0_hstraight; refine wp_ld_u64 pS 0 (by omega) hmAccL (by dsimp only [Arg.val]; rfl) ?_
          c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hnvLoB => ?_)
          c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hnvHiB => ?_)
          c0_hstraight
          refine wp_st_u64 pS 0 (by omega) hmAccL (by dsimp only [Arg.val]; rfl) fun mZ hmAccZ =>
            ?_
          dsimp only [Arg.val] at hmAccZ hnvLoB hnvHiB hpMul hcvVal; c0_hstraight; apply hJc1
          exact lstate_const hnvPos (by omega) rfl haL hsL hshLt hpshLt hpLo hpHi hpMul hnvLoB
            hnvHiB (rot_acc_mem hmAccZ) haccB hstkK1 hpop hcvVal
        · obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htL
          have hbNr := nodeRec_bounds_of_rawDagCtx hctx htL hnr
          have htNr := dag_arith_typ hctx htL hnr; have hfNr := raw_opar_nat hctx htL hnr
          have hnegSc : (-sc).toInt = -sc.toInt := neg_i64_exact (by omega) (by omega)
          have hsp1_1 : ((sp - 1) + (1 : Val i64)).toNat = sp1.toNat + 1 := by
            change (sp1 + 1#64).toNat = _; bv_omega
          have hsp1_2 : ((sp - 1) + (2 : Val i64)).toNat = sp1.toNat + 2 := by
            change (sp1 + 2#64).toNat = _; bv_omega
          refine wp_naddr hAddr hdag hmDL hstIn0 hstCert
            (by dsimp only [Arg.val]; rw [hnbEq]; exact htL) ?_
          refine wp_load_nr_op_ar hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL) (congrArg
            (_ + ·) rfl) ?_
          c0_hstraight
          refine wp_load_nr_op_ar hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL) (congrArg
            (_ + ·) rfl) ?_
          c0_hstraight; refine wp_fwd_P1 _ hJc1 fun _ hJs => ?_
          refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJtrF => ?_
          · have hnp := hnodePack tid.toNat (by rw [haNodesSz]; exact htL)
            refine wp_spack hSpack (by dsimp only [Arg.val]; rwa [hstIn0, hstCert])
              (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; exact hmDL)
              (by dsimp only [Arg.val]; rw [hnbEq]; exact htL)
              (by dsimp only [Arg.val]; exact hnp.1) ?_
            have hspMatch : SortPackMatches (d.nodeSortExt tid.toNat) (rawNodeSpack in0 cert
              tid.toNat) := hnp.2.2
            refine wp_join_grp_mem (fun (uiBv, ()) => (uiBv = 1#32 ∧ d.nodeSortExt tid.toNat =
              .int) ∨ (uiBv = 0#32 ∧ aS ≠ 0 ∧ d.nodeSortExt tid.toNat = .real)) (fun ⟨uiBv, ⟨⟩⟩ hui
              => ?_) (fun _ hJui => ?_)
            · refine wp_tern1 (wp_tern1 (wp_tern1 (wp_tern1 ?_)))
              refine wp_fwd_P1 _ hJs fun _ hJs1 => ?_
              refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe1 => ?_
              · refine wp_fwd_P1 _ hJs1 fun _ hJs2 => ?_
                refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe2 => ?_
                · refine wp_fwd_P1 _ hJs2 fun _ hJs3 => ?_
                  refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe3 => ?_
                  · refine wp_fwd_P1 _ hJs3 fun _ hJs4 => ?_
                    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJe4 => ?_
                    · c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => hret0_L)
                      c0_hstraight; refine wp_jnz_split' (fun hopMB => ?_) (fun _ => hret0_L)
                      have har2 : nr.ar = .inline2 := (arity_of_op_ar hfNr.2.2.2 har2B
                        (by decide)).2.1 rfl
                      have hopMul : (uiBv = 1#32 ∧ d.nodeSortExt tid.toNat = .int ∧ nr.op =
                        NodeOp.intMul.toUInt16 ∧ d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt
                        nr.a1.toNat = .int) ∨ (uiBv = 0#32 ∧ aS ≠ 0 ∧ d.nodeSortExt tid.toNat =
                        .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧ d.nodeSortExt nr.a0.toNat = .real
                        ∧ d.nodeSortExt nr.a1.toNat = .real) := by
                        have ho := op_of_dec (op1 := .intMul) (op2 := .realMul) hfNr.2.2.1 hopMB
                          rfl rfl
                        rcases hui with ⟨rfl, htI⟩ | ⟨rfl, hasNe, htR⟩
                        · simp only [↓reduceIte] at ho
                          exact Or.inl ⟨rfl, htI, ho, (htNr.2.2.1 har2).1 (Or.inr (Or.inr ho))⟩
                        · simp only [show (0#32 = 1#32) ↔ False by decide, ↓reduceIte] at ho
                          exact Or.inr ⟨rfl, hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inr (Or.inr
                            ho))⟩
                      have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
                        rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
                        · rcases hopMul with ⟨_, _, ho, _⟩ | ⟨_, _, _, ho, _⟩ <;>
                            rw [ho] at hbad <;> exact absurd hbad (by decide)
                        · exact ⟨Nat.lt_trans h0 htL, Nat.lt_trans h1 htL⟩
                      refine wp_load_nr_a0 hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
                        rfl ?_
                      refine wp_read_const hReadC hctx hmDL hstIn0 hstCert
                        (by dsimp only [Arg.val]; rw [hfNr.1]; exact hchLt.1)
                        (by dsimp only [Arg.val]; exact hasLe) fun c0 hc0Ok => ?_
                      c0_hstraight
                      refine wp_load_nr_a1 hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
                        (congrArg (_ + ·) rfl) ?_
                      refine wp_read_const hReadC hctx hmDL hstIn0 hstCert
                        (by dsimp only [Arg.val]; rw [hfNr.2.1]; exact hchLt.2)
                        (by dsimp only [Arg.val]; exact hasLe) fun c1 hc1Ok => ?_
                      refine wp_fwd_P1 _ hJs4 fun _ hJs6 => ?_
                      refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) fun _ hJm1 => ?_
                      · c0_hstraight; refine wp_jnz_split' (fun hc1B => ?_) (fun _ => hret0_L)
                        c0_hstraight; refine wp_jnz_split' (fun hspLtB => ?_) (fun _ => hret0_L)
                        have hsp1Lt : sp1.toNat < sCp := by
                          dsimp only [Arg.val] at hspLtB
                          rw [BitVec.ult, decide_eq_true_eq, hcVE] at hspLtB; exact hspLtB
                        rcases hc1Ok (of_decide_eq_true hc1B) with ⟨_, _, hc1Sh, hc1V⟩
                        c0_hstraight; refine wp_mul_i64 hMul fun nenc hnencOk => ?_
                        c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hnNe0B => ?_)
                        rcases hnencOk (and1_ne0 (of_decide_eq_false hnNe0B)) with ⟨_, _, hnSh,
                          hnMul⟩
                        refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                          (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1
                          mM1 haddr1 hmM1 => ?_
                        refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega)
                          hmM1 haddr1 fun mM2 hmM2 => ?_
                        dsimp only [Arg.val] at hmM2; c0_hstraight; apply hJs6; rw [hsp1_1]
                        exact lstate_mul true hctx htL hnr har2 rfl hopMul hchLt
                          hc1Sh hnSh (by dsimp only [Arg.val] at hnMul; exact hnMul)
                          (by dsimp only [Arg.val] at hc1V
                              rwa [hfNr.2.1, UInt32.toNat_toBitVec] at hc1V)
                          hsp1Lt haL hsL (rot_stk_mem hmM2) haccB hstkK1 hpop
                      · c0_hstraight; refine wp_jnz_split' (fun hc0B => ?_) (fun _ => hJm1 ()
                          trivial)
                        c0_hstraight; refine wp_jnz_split' (fun hspLtB => ?_) (fun _ => hJm1 ()
                          trivial)
                        have hsp1Lt : sp1.toNat < sCp := by
                          dsimp only [Arg.val] at hspLtB
                          rw [BitVec.ult, decide_eq_true_eq, hcVE] at hspLtB; exact hspLtB
                        rcases hc0Ok (of_decide_eq_true hc0B) with ⟨_, _, hc0Sh, hc0V⟩
                        c0_hstraight; refine wp_mul_i64 hMul fun nenc hnencOk => ?_
                        c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hnNe0B => ?_)
                        rcases hnencOk (and1_ne0 (of_decide_eq_false hnNe0B)) with ⟨_, _, hnSh,
                          hnMul⟩
                        c0_hstraight; refine wp_load_nr_a1 hdag hmDL (nid := tid.toNat)
                          (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                        c0_hstraight
                        refine wp_st_u64 sB (2 * sp1.toNat) (by omega) hmStkL (stk_addr_even hsPE
                          (by omega)) fun mM1 hmM1 => ?_
                        dsimp only [Arg.val] at hmM1; c0_hstraight
                        refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega)
                          hmM1 (stk_addr_odd hsPE hsp1OffOk) fun mM2 hmM2 => ?_
                        dsimp only [Arg.val] at hmM2; c0_hstraight; apply hJs6; rw [hsp1_1]
                        exact lstate_mul false hctx htL hnr har2 rfl hopMul hchLt
                          hc0Sh hnSh (by dsimp only [Arg.val] at hnMul; exact hnMul)
                          (by dsimp only [Arg.val] at hc0V
                              rwa [hfNr.1, UInt32.toNat_toBitVec] at hc0V)
                          hsp1Lt haL hsL (rot_stk_mem hmM2) haccB hstkK1 hpop
                    · c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => hJe4 ()
                        trivial)
                      c0_hstraight; refine wp_jnz_split' (fun hopSB => ?_) (fun _ => hJe4 ()
                        trivial)
                      c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp2B => ?_)
                      have har2 : nr.ar = .inline2 := (arity_of_op_ar hfNr.2.2.2 har2B
                        (by decide)).2.1 rfl
                      have hsp2Le : sp1.toNat + 2 ≤ sCp := by
                        dsimp only [Arg.val] at hsp2B
                        rw [BitVec.ult, decide_eq_false_iff_not, hcVE, hsp1_2] at hsp2B; omega
                      refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                        (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1
                        mS1 haddr1 hmS1 => ?_
                      refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega) hmS1
                        haddr1 fun mS2 hmS2 => ?_
                      dsimp only [Arg.val] at hmS2; c0_hstraight
                      refine wp_load_nr_a1 hdag (by framecalc using hmS2) (nid := tid.toNat)
                        (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                      c0_hstraight; refine wp_st_u64 sB (2 * (sp1.toNat + 1))
                        (by simp only [List.length_set]; omega) hmS2
                        (by dsimp only [Arg.val]; rw [← hsp1_1]
                            exact stk_addr_even hsPE (by rw [hsp1_1]; omega))
                        fun mS3 hmS3 => ?_
                      dsimp only [Arg.val] at hmS3; c0_hstraight
                      refine wp_st_u64 sB (2 * (sp1.toNat + 1) + 1)
                        (by simp only [List.length_set]; omega) hmS3
                        (by dsimp only [Arg.val]; rw [← hsp1_1]
                            exact stk_addr_odd hsPE (by rw [hsp1_1]; omega))
                        fun mS4 hmS4 => ?_
                      dsimp only [Arg.val] at hmS4; c0_hstraight; apply hJs4; rw [hsp1_2]
                      exact lstate_bin true hctx htL hnr har2 hui
                        (by dsimp only [Arg.val] at hopSB; exact hopSB) hnegSc hsp2Le haL hsL
                        (rot_stk_mem hmS4) haccB hstkK1 hpop
                  · c0_hstraight; refine wp_jnz_split' (fun har3B => ?_) (fun _ => hJe3 () trivial)
                    c0_hstraight; refine wp_jnz_split' (fun hopPB => ?_) (fun _ => hJe3 () trivial)
                    c0_hstraight
                    refine wp_load_nr_a1 hdag hmDL (nid := tid.toNat) (by rw [hnbEq]; exact htL)
                      (congrArg (_ + ·) rfl) ?_
                    c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hspPB => ?_)
                    have harP : nr.ar = .pooled := (arity_of_op_ar hfNr.2.2.2 har3B
                      (by decide)).2.2 rfl
                    have hopPAdd : (uiBv = 1#32 ∧ d.nodeSortExt tid.toNat = .int ∧ nr.op =
                      NodeOp.intAdd.toUInt16) ∨ (uiBv = 0#32 ∧ aS ≠ 0 ∧ d.nodeSortExt tid.toNat =
                      .real ∧ nr.op = NodeOp.realAdd.toUInt16) := by
                      have ho := op_of_dec (op1 := .intAdd) (op2 := .realAdd) hfNr.2.2.1 hopPB
                        rfl rfl
                      rcases hui with ⟨rfl, htI⟩ | ⟨rfl, hasNe, htR⟩
                      · simp only [↓reduceIte] at ho; exact Or.inl ⟨rfl, htI, ho⟩
                      · simp only [show (0#32 = 1#32) ↔ False by decide, ↓reduceIte] at ho
                        exact Or.inr ⟨rfl, hasNe, htR, ho⟩
                    have hbP := hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harP
                    rcases hbP.2 with ⟨hbad, _⟩ | ⟨_, ha1Ge2, hpoolChLt⟩
                    · rcases hopPAdd with ⟨_, _, ho⟩ | ⟨_, _, _, ho⟩ <;>
                        rw [ho] at hbad <;> exact absurd hbad (by decide)
                    have hspPLe : sp1.toNat + nr.a1.toNat ≤ sCp := by
                      dsimp only [Arg.val] at hspPB
                      rw [BitVec.ult, decide_eq_false_iff_not, hcVE, hfNr.2.1] at hspPB
                      have := nr.a1.toNat_lt
                      have hA : ((sp - 1) + BitVec.setWidth 64 nr.a1.toBitVec).toNat = sp1.toNat +
                        nr.a1.toNat := by
                        change (sp1 + BitVec.setWidth 64 nr.a1.toBitVec).toNat = _
                        rw [BitVec.toNat_add, BitVec.toNat_setWidth, UInt32.toNat_toBitVec,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                      rw [hA] at hspPB; omega
                    refine wp_pool_base hPoolBase (by dsimp only [Arg.val]; rwa [hstIn0, hstCert])
                      (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; exact hmDL) ?_
                    exact wp_ploop hRd32 hctx htL hnr hnbEq rfl
                      (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; rfl) hsPE hsBF
                      harP ha1Ge2 hbP.1 hpoolChLt hspPLe haL hsL hmL haccB hstkK1 hpop
                      ⟨fun has0 => by rcases hopPAdd with ⟨_, _, ho⟩ | ⟨_, hne, _⟩
                                      · exact ho
                                      · exact absurd has0 hne,
                       fun _ => by rcases hopPAdd with ⟨_, htI, ho⟩ | ⟨_, _, htR, ho⟩
                                   · exact Or.inl ⟨htI, ho⟩
                                   · exact Or.inr ⟨htR, ho⟩⟩ hJs3
                · c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => hJe2 () trivial)
                  c0_hstraight; refine wp_jnz_split' (fun hopAB => ?_) (fun _ => hJe2 () trivial)
                  c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp2B => ?_)
                  have har2 : nr.ar = .inline2 := (arity_of_op_ar hfNr.2.2.2 har2B (by decide)).2.1
                    rfl
                  have hsp2Le : sp1.toNat + 2 ≤ sCp := by
                    dsimp only [Arg.val] at hsp2B
                    rw [BitVec.ult, decide_eq_false_iff_not, hcVE, hsp1_2] at hsp2B; omega
                  refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                    (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1 mA1
                    haddr1 hmA1 => ?_
                  refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega) hmA1
                    haddr1 fun mA2 hmA2 => ?_
                  dsimp only [Arg.val] at hmA2; c0_hstraight
                  refine wp_load_nr_a1 hdag (by framecalc using hmA2) (nid := tid.toNat)
                    (by rw [hnbEq]; exact htL) (congrArg (_ + ·) rfl) ?_
                  c0_hstraight; refine wp_st_u64 sB (2 * (sp1.toNat + 1))
                    (by simp only [List.length_set]; omega) hmA2
                    (by dsimp only [Arg.val]; rw [← hsp1_1]
                        exact stk_addr_even hsPE (by rw [hsp1_1]; omega))
                    fun mA3 hmA3 => ?_
                  dsimp only [Arg.val] at hmA3; c0_hstraight
                  refine wp_st_u64 sB (2 * (sp1.toNat + 1) + 1)
                    (by simp only [List.length_set]; omega) hmA3
                    (by dsimp only [Arg.val]; rw [← hsp1_1]
                        exact stk_addr_odd hsPE (by rw [hsp1_1]; omega))
                    fun mA4 hmA4 => ?_
                  dsimp only [Arg.val] at hmA4; c0_hstraight; apply hJs2; rw [hsp1_2]
                  exact lstate_bin false hctx htL hnr har2 hui
                    (by dsimp only [Arg.val] at hopAB; exact hopAB) rfl hsp2Le haL hsL (rot_stk_mem
                    hmA4) haccB hstkK1 hpop
              · c0_hstraight; refine wp_jnz_split' (fun har1B => ?_) (fun _ => hJe1 () trivial)
                c0_hstraight; refine wp_jnz_split' (fun hopNB => ?_) (fun _ => hJe1 () trivial)
                c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp1LtB => ?_)
                have har1 : nr.ar = .inline1 := (arity_of_op_ar hfNr.2.2.2 har1B (by decide)).1 rfl
                have hopNeg : (d.nodeSortExt tid.toNat = .int ∧ nr.op = NodeOp.intNegOp.toUInt16) ∨
                  (aS ≠ 0 ∧ d.nodeSortExt tid.toNat = .real ∧ nr.op = NodeOp.realNegOp.toUInt16)
                  := by
                  have ho := op_of_dec (op1 := .intNegOp) (op2 := .realNegOp) hfNr.2.2.1 hopNB
                    rfl rfl
                  rcases hui with ⟨rfl, htI⟩ | ⟨rfl, hasNe, htR⟩
                  · simp only [↓reduceIte] at ho; exact Or.inl ⟨htI, ho⟩
                  · simp only [show (0#32 = 1#32) ↔ False by decide, ↓reduceIte] at ho
                    exact Or.inr ⟨hasNe, htR, ho⟩
                have hsp1Lt : sp1.toNat < sCp := by
                  dsimp only [Arg.val] at hsp1LtB
                  rw [BitVec.ule, decide_eq_false_iff_not, hcVE] at hsp1LtB; omega
                refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
                  (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1 mN1
                  haddr1 hmN1 => ?_
                c0_hstraight
                refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega) hmN1
                  haddr1 fun mN2 hmN2 => ?_
                dsimp only [Arg.val] at hmN2; c0_hstraight; apply hJs1; rw [hsp1_1]
                exact lstate_unary false hctx htL hnr har1 hsp1Lt haL hsL (rot_stk_mem hmN2) haccB
                  hstkK1 hpop ⟨hnegSc, hopNeg⟩
            · c0_hstraight; refine wp_jnz_split' (fun has0B => ?_) (fun hasNeB => ?_)
              · have has0 : aS = 0 := congrArg BitVec.toNat (of_decide_eq_true has0B)
                have htI : d.nodeSortExt tid.toNat = .int := by
                  have h1 := htS.2; simp only [has0, ↓reduceIte] at h1; exact h1
                c0_hstraight; exact hJui _ (Or.inl ⟨rfl, htI⟩)
              · have hasNe : aS ≠ 0 := fun hz => (of_decide_eq_false hasNeB) (BitVec.eq_of_toNat_eq
                  hz)
                c0_hstraight; refine wp_jnz_split' (fun hspIB => ?_) (fun hspNeB => ?_)
                · c0_hstraight; exact hJui _ (Or.inl ⟨rfl, hspMatch.2.1.mp (of_decide_eq_true
                    hspIB)⟩)
                · have hneI : d.nodeSortExt tid.toNat ≠ .int := fun hI => (of_decide_eq_false
                    hspNeB) (hspMatch.2.1.mpr hI)
                  have htIR : d.nodeSortExt tid.toNat = .int ∨ d.nodeSortExt tid.toNat = .real := by
                    have h1 := htS.2; simp only [hasNe, ↓reduceIte] at h1; exact h1
                  c0_hstraight; exact hJui _ (Or.inr ⟨rfl, hasNe, htIR.resolve_left hneI⟩)
          · c0_hstraight; refine wp_jnz_split' (fun hasNeB => ?_) (fun _ => hJtrF () trivial)
            c0_hstraight; refine wp_jnz_split' (fun har1B => ?_) (fun _ => hJtrF () trivial)
            c0_hstraight; refine wp_jnz_split' (fun hopTRB => ?_) (fun _ => hJtrF () trivial)
            c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp1LtB => ?_)
            have hasNe : aS ≠ 0 := fun hz => (bne_iff_ne.mp hasNeB) (BitVec.eq_of_toNat_eq hz)
            have har1 : nr.ar = .inline1 := (arity_of_op_ar hfNr.2.2.2 har1B (by decide)).1 rfl
            have hopTR : nr.op = NodeOp.toReal.toUInt16 := by
              have h1 := congrArg BitVec.toNat (of_decide_eq_true hopTRB)
              change ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32).toNat = _ at h1
              rw [hfNr.2.2.1] at h1; exact UInt16.toNat_inj.mp h1
            have hsp1Lt : sp1.toNat < sCp := by
              dsimp only [Arg.val] at hsp1LtB
              rw [BitVec.ule, decide_eq_false_iff_not, hcVE] at hsp1LtB; omega
            refine wp_st_a0 (nid := tid.toNat) hdag (by rw [hnbEq]; exact htL) rfl hsPE
              (by change 2 * sp1.toNat + 1 < _; omega) hsp1OffOk hmDL hmStkL fun addr1 mT1 haddr1
              hmT1 => ?_
            refine wp_st_u64 sB (2 * sp1.toNat + 1) (by rw [List.length_set]; omega) hmT1 haddr1
              fun mT2 hmT2 => ?_
            dsimp only [Arg.val] at hmT2; c0_hstraight; apply hJs; rw [hsp1_1]
            exact lstate_unary true hctx htL hnr har1 hsp1Lt haL hsL (rot_stk_mem hmT2) haccB
              hstkK1 hpop ⟨hasNe, hopTR, rfl⟩
      · rcases hmvCase with ⟨rfl, _⟩ | ⟨_, hS⟩
        · exact absurd rfl (of_decide_eq_false hmvNeB)
        · c0_hstraight; exact hJc (sp1, ()) mlV hS
#assert_std3 cpc_lin_read_const_wp
#assert_std3 cpc_lin_accum_expr_wp
end
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
