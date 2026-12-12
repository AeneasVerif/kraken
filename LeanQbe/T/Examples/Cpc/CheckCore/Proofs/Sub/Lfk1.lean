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
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 1 (`Sub.Lfk1`)
FrameCalc `<= std3` WP proofs for `cpc_lin_read_const` and `cpc_lin_accum_expr`.
-/
set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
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
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Pure BitVec & Signed Shift Helpers -/

public theorem bv64_bounds52_of_ugt_false {x : BitVec 64}
    (h : (0x1FFFFFFFFFFFFE#64 : BitVec 64).ult (x + 0xFFFFFFFFFFFFF#64) = false) :
    -0x10000000000000 < x.toInt ∧ x.toInt < 0x10000000000000 := by
  have hle : (x + 0xFFFFFFFFFFFFF#64).toNat ≤ 0x1FFFFFFFFFFFFE := by
    rw [BitVec.ult, decide_eq_false_iff_not] at h
    change ¬ 0x1FFFFFFFFFFFFE < (x + 0xFFFFFFFFFFFFF#64).toNat at h; omega
  have hadd : (x + 0xFFFFFFFFFFFFF#64).toNat = (x.toNat + 0xFFFFFFFFFFFFF) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; rfl
  rw [hadd] at hle; have hxLt := x.isLt; have hcond := BitVec.toInt_eq_toNat_cond x
  split at hcond <;> omega
public theorem lfkDirtyCovers_set0 {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    {nDirty ovf : Nat} {nv : BitVec 64} (h : LfkDirtyCovers accWs dirtyWs nDirty ovf) :
    LfkDirtyCovers (accWs.set 0 nv) dirtyWs nDirty ovf := by
  intro hovf v hv1 hvLt hne; rw [List.length_set] at hvLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 0 ≠ v),
    ← List.getD_eq_getElem?_getD] at hne; exact h hovf v hv1 hvLt hne
public theorem lfkDirtyCovers_set_push {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    {nDirty ovf v : Nat} {nv : BitVec 64} (hnd : nDirty < dirtyWs.length) (hv32 : v < 2 ^ 32)
    (h : LfkDirtyCovers accWs dirtyWs nDirty ovf) :
    LfkDirtyCovers (accWs.set v nv) (dirtyWs.set nDirty (BitVec.ofNat 32 v)) (nDirty + 1) ovf := by
  intro hovf u hu1 huLt hne; rw [List.length_set] at huLt
  by_cases huv : u = v
  · subst huv; refine ⟨nDirty, Nat.lt_succ_self _, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hnd, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv32]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm huv),
      ← List.getD_eq_getElem?_getD] at hne
    rcases h hovf u hu1 huLt hne with ⟨i, hiLt, hiEq⟩
    refine ⟨i, Nat.lt_trans hiLt (Nat.lt_succ_self _), ?_⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : nDirty ≠ i),
      ← List.getD_eq_getElem?_getD]
public theorem lfkDirtyCovers_set_ovf {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    {nDirty v : Nat} {nv : BitVec 64} : LfkDirtyCovers (accWs.set v nv) dirtyWs nDirty 1 :=
  fun h => nomatch h
private theorem add_i64_exact {a b : BitVec 64} (hlo : -(2 ^ 62 : Int) ≤ a.toInt + b.toInt) (hhi :
    a.toInt + b.toInt < 2 ^ 62) : (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
public theorem neg_i64_exact {a : BitVec 64} (hlo : -(2 ^ 62 : Int) < a.toInt) (hhi : a.toInt < 2
    ^ 62) : (-a).toInt = -a.toInt := by
  rw [BitVec.toInt_neg]; exact Int.bmod_eq_of_le (by omega) (by omega)
private theorem sub_off_i64 {r : BitVec 64} (hr : r.toNat < 0x20000000000000) : (r -
    0x10000000000000#64).toInt = (r.toNat : Int) - 0x10000000000000 := by
  rw [BitVec.toInt_sub]
  have h1 : r.toInt = (r.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h2 : (0x10000000000000#64 : BitVec 64).toInt = 0x10000000000000 := by decide
  rw [h1, h2]; exact Int.bmod_eq_of_le (by omega) (by omega)
public theorem and1_ne0 {x : BitVec 64} (hne : (x &&& 1#64) ≠ 0#64) : (x &&& 1#64) = 1#64 := by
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
public theorem zext32_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
public theorem wp_join_grp_l1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val
    ts → Mem 64 → Prop) (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m') (hentry : ∀ J : Cont ts,
    (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) : wp Γ Q X (.group (sig := [ts])
    (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc; exact hentry J fun xs m' hp => hc.1 xs m' (hbody xs m' hp)
public theorem wp_join_grp_mem_l1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ xs, P xs → wp Γ Q X (body xs) m)
    (hentry : ∀ J : Cont ts, (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp_l1 (fun xs m' => m' = m ∧ P xs) (fun xs _ ⟨h, hp⟩ => h ▸ hbody xs hp) (fun J hJ =>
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
public theorem wp_spack {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hSpack :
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
public theorem wp_naddr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (hAddr :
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
public theorem wp_load_nr_a0_l1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} {p0
    pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat} {a : Arg Val i64} {k :
    Val i32 → Expr Val Cont rs} (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆
    bytes pC cert ⋆ R) m) (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC
    in0 cert nid) (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a0) m) : wp Γ Q X (.load i32 a k) m
    := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_zero rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert nid).slice_a0 hk
public theorem wp_load_nr_a1_l1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} {p0
    pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat} {a : Arg Val i64} {k :
    Val i32 → Expr Val Cont rs} (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆
    bytes pC cert ⋆ R) m) (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC
    in0 cert nid + 4#64) (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a1) m) : wp Γ Q X (.load i32 a
    k) m := by
  obtain ⟨_, hmN⟩ := focus_rawNodeRec hdag hnid (by unfold cpcBufs; simpa [sep_assoc] using hm)
  exact wp_load_bytes_off 4 rfl (by decide) hmN ha
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide)
    (by rw [(rawNodeRec in0 cert nid).toBytes_length]; decide) (rawNodeRec in0 cert nid).slice_a1 hk
public theorem wp_load_nr_op_ar_l1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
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
public theorem dagView_nodeRec?_of_lt {p : Prob} {c : Cert} {nid : Nat} (h : nid < (⟨p, c⟩ :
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
public theorem dag_node_val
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
public theorem dag_arith_typ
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
public theorem rawDagCtx_bounds (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) :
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
public theorem raw_opar_nat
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
/-! ## 3. Linear Accumulator Algebra, Stack Helpers, & `cpc_lin_accum_expr_wp` -/

private theorem l1_sep_rot12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rw [← sep_assoc]; exact h

private theorem l1_sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_cast h (by ac_rfl)

public theorem wp_pool_base {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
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
      hctx.1.2.1, by omega, l1_sep_rot12 hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk
  · have hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by rw [← hpHdr, ← hnP]; omega
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    refine hRd32 _ m _ X ⟨pC, cert, c.header.layout.poolXOff / 4, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp only [rawLocalPoolBase, hge, decide_true, ↓reduceIte, ← hcHdr]
         rw [show 4 * (c.header.layout.poolXOff / 4) = c.header.layout.poolXOff by omega],
      (rawDagCtx_bounds hctx).2.1, by omega, l1_sep_swap12 hm, ?_⟩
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
@[expose] public def stkPairs (sW : List (BitVec 64)) (sp : Nat) : List (Nat × Int) :=
    (List.range sp).map fun i => ((sW.getD (2 * i) 0#64).toNat, (sW.getD (2 * i + 1) 0#64).toInt)
@[expose] public def stkEvalInt (ival : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (t, s) :: rest => s * ival t + stkEvalInt ival rest
@[expose] public def stkEvalReal {R : Type} [RealField R] (nval : Nat → R) : List (Nat × Int) → R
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
public theorem carve_stk {sB : BitVec 64} {rB : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : sB.toNat + rB < 2 ^ 64) (hm : (region sB rB ⋆ R) m) :
    let sCp := rB / 16; ∃ sW : List (BitVec 64), sW.length = 2 * sCp ∧
      (array (t := i64) sB sW ⋆
        region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ R) m := by
  obtain ⟨sW, hlen, hm1⟩ := region_carve_array64_frame (cnt := 2 * (rB / 16)) (by omega) (by omega)
    hm
  rw [show 8 * (2 * (rB / 16)) = 16 * (rB / 16) by omega, array64_eq_array] at hm1
  exact ⟨sW, hlen, sep_cast hm1 (by ac_rfl)⟩
public theorem uncarve_stk {sB : BitVec 64} {rB : Nat} {sW : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : sB.toNat + rB < 2 ^ 64) (hlen : sW.length = 2 * (rB / 16)) (hm : (array (t
    := i64) sB sW ⋆ region (sB + BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ R) m) :
    (region sB rB ⋆ R) m := by
  let cap16 := 16 * (rB / 16)
  have hmA : (array64 sB sW ⋆ (region (sB + BitVec.ofNat 64 cap16) (rB - cap16) ⋆ R)) m := by
    rw [array64_eq_array]; exact l1_sep_rot12 hm
  have hr1 : (region sB cap16 ⋆
      (region (sB + BitVec.ofNat 64 cap16) (rB - cap16) ⋆ R)) m :=
    sep_mono (P := array64 sB sW) (P' := region sB cap16) (fun _ h => by
      have h1 := array64_to_region_len hlen (by omega) h
      rwa [show 8 * (2 * (rB / 16)) = cap16 by omega] at h1) hmA
  have hr2 : ((region sB cap16 ⋆
      region (sB + BitVec.ofNat 64 cap16) (rB - cap16)) ⋆ R) m := by
    rw [sep_assoc]; exact hr1
  rwa [region_merge_of_sum rfl (by omega : cap16 + (rB - cap16) = rB) (by omega)] at hr2
@[expose] public def dagNval {R : Type} [RealField R] (d : DagView)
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
public theorem wp_scale_const {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hScaleC : Γ.Has "cpc_lin_scale_const" cpcLinScaleConstSpec)
    {wfMode : WfMode} {p0 pC : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)}
    {aNd : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {aIn0 aCert : Arg Val i64} {aTid : Arg Val i32} {aSc aAs : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (haIn0 : aIn0.val = p0) (haCert : aCert.val = pC)
    (htid : aTid.val.toNat < (⟨p, c⟩ : DagView).nNodes) (has : aAs.val.toNat ≤ 1)
    (hk : ∀ r : Val i64,
      ((r &&& 1#64) = 1#64 →
        let d : DagView := ⟨p, c⟩; let pv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
        (-0x10000000000000 < pv) ∧ pv < 0x10000000000000 ∧ (r >>> 1).toNat < 0x20000000000000 ∧
        (if aAs.val = 0#64 then
          d.nodeSortExt aTid.val.toNat = .int ∧
            ∀ ival, IsIntHom d ival → aSc.val.toInt * ival aTid.val.toNat = pv
        else
          (d.nodeSortExt aTid.val.toNat = .int ∧
            ∀ ival, IsIntHom d ival → aSc.val.toInt * ival aTid.val.toNat = pv) ∨
          (d.nodeSortExt aTid.val.toNat = .real ∧
            ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
              IsRealHom d ival rval →
              RealField.ofInt aSc.val.toInt * rval aTid.val.toNat = RealField.ofInt pv))) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32, i64, i64]) "cpc_lin_scale_const"
      (aIn0, aCert, aTid, aSc, aAs, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]
  exact hScaleC _ m _ X ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htid, has, hm, hk⟩
public theorem wp_ld_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
    BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg Val i64} {k : Val i64
    → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m) (ha : a.val =
    base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs.getD i 0#64)) m) : wp Γ Q X (.load i64 a
    k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (by rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm) ?_
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rwa [← hgd]
public theorem wp_st_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64} (base :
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
@[expose] public def LCons (d : DagView) (vmT : List UInt32)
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
@[expose] public def LPop (d : DagView) (vmT : List UInt32)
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
public abbrev LMem (p0 pC pW pS : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (nVars rB : Nat)
    (aW sW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let sB := pS + BitVec.ofNat 64 (8 * nVars); let sCp := rB / 16
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ array (t := i64) sB
    sW ⋆ region (sB + BitVec.ofNat 64 (16 * sCp)) (rB - 16 * sCp) ⋆ F
public abbrev LBnd (aW : List (BitVec 64)) (nVars : Nat) : Prop := ∀ v < nVars, -0x10000000000000
    < (aW.getD v 0#64).toInt ∧ (aW.getD v 0#64).toInt < 0x10000000000000
public abbrev LSort (d : DagView) (aS t : Nat) : Prop := t < d.nNodes ∧ (if aS = 0 then
    d.nodeSortExt t = .int else d.nodeSortExt t = .int ∨ d.nodeSortExt t = .real)
public abbrev LStk (d : DagView) (sW : List (BitVec 64)) (aS sp : Nat) : Prop :=
  ∀ i < sp, LSort d aS (sW.getD (2 * i) 0#64).toNat
@[expose] public def LFastF (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (aW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  match fMode with
  | none => F
  | some (fscr, htCap, htWs) =>
    fun m => ∃ (nDirty ovf : Nat) (dirtyWs : List (BitVec 32)),
      nDirty ≤ 256 ∧ ovf ≤ 1 ∧ dirtyWs.length = 256 ∧
      LfkDirtyCovers aW dirtyWs nDirty ovf ∧
      (array (t := i64) fscr
        [BitVec.ofNat 64 nDirty, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirtyWs ⋆
       array (t := i32) (fscr + 1056#64) htWs ⋆ F) m

public theorem sep_lfast_elim {fscr : BitVec 64} {htCap : Nat} {htWs : List (BitVec 32)}
    {aW : List (BitVec 64)} {F R : Mem 64 → Prop} {m : Mem 64}
    (h : (LFastF (some (fscr, htCap, htWs)) aW F ⋆ R) m) :
    ∃ (nd ovf : Nat) (dirty : List (BitVec 32)),
      nd ≤ 256 ∧ ovf ≤ 1 ∧ dirty.length = 256 ∧ LfkDirtyCovers aW dirty nd ovf ∧
      (array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
       F ⋆ R) m := by
  rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩, hm2⟩
  refine ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, ?_⟩
  have h1 : ((array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆ F) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_cast h1 (by ac_rfl)

public theorem sep_lfast_intro {fscr : BitVec 64} {htCap nd ovf : Nat}
    {dirty htWs : List (BitVec 32)} {aW : List (BitVec 64)} {F R : Mem 64 → Prop} {m : Mem 64}
    (hnd : nd ≤ 256) (hovf : ovf ≤ 1) (hdL : dirty.length = 256)
    (hcov : LfkDirtyCovers aW dirty nd ovf)
    (h : (array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆ F ⋆ R) m) :
    (LFastF (some (fscr, htCap, htWs)) aW F ⋆ R) m := by
  have h1 : ((array (t := i64) fscr
        [BitVec.ofNat 64 nd, BitVec.ofNat 64 ovf,
         BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
       array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
       F) ⋆ R) m := sep_cast h (by ac_rfl)
  exact sep_mono (fun _ hm1 => ⟨nd, ovf, dirty, hnd, hovf, hdL, hcov, hm1⟩) h1

private theorem lfastF_set0 {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
    {aW : List (BitVec 64)} {nv : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : LFastF fMode aW F m) : LFastF fMode (aW.set 0 nv) F m := by
  cases fMode with
  | none => exact h
  | some p =>
    rcases p with ⟨fscr, htCap, htWs⟩
    rcases h with ⟨nd, ovf, dWs, hnd, hovf, hdL, hcov, hm⟩
    exact ⟨nd, ovf, dWs, hnd, hovf, hdL, lfkDirtyCovers_set0 hcov, hm⟩

@[expose] public def LState (d : DagView) (p0 pC pW pS : BitVec 64)
    (in0 cert : List UInt8) (st : CpcState) (vmT : List UInt32)
    (rT : Nat) (scale : Int) (nVars aS rB : Nat)
    (aW0 : List (BitVec 64)) (fMode : Option (BitVec 64 × Nat × List (BitVec 32)))
    (F : Mem 64 → Prop) (sp : Nat) (m : Mem 64) : Prop :=
  sp ≤ rB / 16 ∧ ∃ (aW sW : List (BitVec 64)), aW.length = nVars ∧ sW.length = 2 * (rB / 16) ∧
    LMem p0 pC pW pS in0 cert st nVars rB aW sW (LFastF fMode aW F) m ∧
    LBnd aW nVars ∧ LStk d sW aS sp ∧ LCons d vmT rT scale aS aW0 aW sW sp
public theorem wp_fwd_P1 {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (P : Val t → Mem 64 → Prop) {J : Cont [t]} (hJ : ∀ x m', P x m' → J (x, ()) m')
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    (h : ∀ J' : Cont [t], (∀ x m', P x m' → J' (x, ()) m') → wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons (fun p => .jump J (Arg.var p.1, ())) .nil)
      entry) m :=
  wp_join_grp_l1 (fun (x, ()) m' => P x m') (fun ⟨x, ⟨⟩⟩ m' hp => hJ x m' hp)
    (fun J' hJ' => h J' fun x m' hp => hJ' (x, ()) m' hp)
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
public theorem stk_addr_even {rsP sB : BitVec 64} {idx : Val i64} (heq : rsP = sB) (h : 16 *
    idx.toNat < 2 ^ 64) : rsP + (idx <<< (OfNat.ofNat 1 : Val i64)) * (8 : Val i64) = sB +
    BitVec.ofNat 64 (8 * (2 * idx.toNat)) := by rw [heq]; exact congrArg (sB + ·) (stk_off_even h)
public theorem stk_addr_odd {rsP sB : BitVec 64} {idx : Val i64} (heq : rsP = sB) (h : 16 *
    idx.toNat + 8 < 2 ^ 64) : rsP + ((idx <<< (OfNat.ofNat 1 : Val i64)) + (1 : Val i64)) * (8 :
    Val i64) = sB + BitVec.ofNat 64 (8 * (2 * idx.toNat + 1)) := by
  rw [heq]; exact congrArg (sB + ·) (stk_off_odd h)
section LinAccStep
variable {d : DagView} {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState} {vmT :
  List UInt32} {rT : Nat} {scale : Int} {nVars aS rB sp1 tid : Nat} {aW0 aW sW : List (BitVec 64)}
  {fMode : Option (BitVec 64 × Nat × List (BitVec 32))} {F : Mem 64 → Prop} {m' : Mem 64}
private theorem lstate_var {v : Nat} {sc nv : BitVec 64} (hsp1Le : sp1 ≤ rB / 16) (haL : aW.length
    = nVars) (hsL : sW.length = 2 * (rB / 16)) (hv1 : 1 ≤ v) (hvLt : v < nVars) (hvmAt : (vmT.getD
    (v - 1) 0).toNat = tid) (hnvEq : nv.toInt = (aW.getD v 0#64).toInt + sc.toInt) (hnvLo :
    -0x10000000000000 < nv.toInt) (hnvHi : nv.toInt < 0x10000000000000) (hm' : LMem p0 pC pW pS in0
    cert st nVars rB (aW.set v nv) sW (LFastF fMode (aW.set v nv) F) m') (haccB : LBnd aW nVars)
    (hstkK : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) : LState d p0 pC pW pS in0 cert st
    vmT rT scale nVars aS rB aW0 fMode F sp1 m' := by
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
private theorem lstate_zero {sc pv : Int} {nv : BitVec 64} (hnvPos : 0 < nVars) (hsp1Le : sp1 ≤ rB
    / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hnvEq : nv.toInt = (aW.getD
    0 0#64).toInt + pv) (hnvLo : -0x10000000000000 < nv.toInt) (hnvHi : nv.toInt <
    0x10000000000000) (hm' : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 nv) sW
    (LFastF fMode aW F) m') (haccB : LBnd aW nVars) (hstkK : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hpv : if aS = 0 then ∀ ival, IsIntHom d ival → sc * ival tid = pv else ∀ (R : Type) [RealField
    R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval → RealField.ofInt sc * dagNval d
    ival rval tid = RealField.ofInt pv) : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB
    aW0 fMode F sp1 m' := by
  have hm'' : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 nv) sW
      (LFastF fMode (aW.set 0 nv) F) m' := by
    unfold LMem at hm' ⊢
    have h1 : (LFastF fMode aW F ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
        array (t := i64) pS (aW.set 0 nv) ⋆ array (t := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆
        region (pS + BitVec.ofNat 64 (8 * nVars) + BitVec.ofNat 64 (16 * (rB / 16)))
          (rB - 16 * (rB / 16)))) m' := sep_cast hm' (by ac_rfl)
    have h2 : (LFastF fMode (aW.set 0 nv) F ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
        array (t := i64) pS (aW.set 0 nv) ⋆ array (t := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆
        region (pS + BitVec.ofNat 64 (8 * nVars) + BitVec.ofNat 64 (16 * (rB / 16)))
          (rB - 16 * (rB / 16)))) m' :=
      sep_mono (fun _ hf => lfastF_set0 (nv := nv) hf) h1
    exact sep_cast h2 (by ac_rfl)
  refine ⟨hsp1Le, aW.set 0 nv, sW, by rw [List.length_set, haL], hsL, hm'', ?_,
    hstkK, ?_⟩
  · intro j hj; by_cases hj0 : j = 0
    · subst hj0; rw [gd_eq _ _ _ _ (by omega)]; exact ⟨hnvLo, hnvHi⟩
    · rw [gd_ne _ _ _ _ _ (Ne.symm hj0)]; exact haccB j hj
  · have hms : (aW.set 0 nv).map BitVec.toInt = (aW.map BitVec.toInt).set 0 ((aW.map
      BitVec.toInt).getD 0 0 + pv) := by
      rw [map_set, show (0 : Int) = (0#64 : BitVec 64).toInt from rfl, gd_map, hnvEq]
    unfold LCons; unfold LPop at hpop
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop hpv ⊢
    · intro ival hih
      rw [hms, laei_z _ (by rw [List.length_map, haL]; exact hnvPos), ← hpv ival hih]; have hp :=
        hpop ival hih; omega
    · intro R _ ival rval hrh
      rw [hms, laer_z _ (by rw [List.length_map, haL]; exact hnvPos), ← hpv R ival rval hrh,
        Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommMonoid.add_comm
        (RealField.ofInt sc * _), ← Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
private theorem lstate_push1 {sc : Int} {t0 s0 : BitVec 64} (hsp1Lt : sp1 < rB / 16) (haL :
    aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm' : LMem p0 pC pW pS in0 cert st nVars
    rB aW ((sW.set (2 * sp1) t0).set (2 * sp1 + 1) s0) (LFastF fMode aW F) m')
    (haccB : LBnd aW nVars) (hstkK : LStk d sW aS sp1) (ht0K : LSort d aS t0.toNat)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hrel : if aS = 0 then ∀ ival, IsIntHom d ival → s0.toInt * ival t0.toNat = sc * ival tid else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval →
    RealField.ofInt s0.toInt * dagNval d ival rval t0.toNat = RealField.ofInt sc * dagNval d ival
    rval tid) :
    LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 1) m' := by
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
    (sp1 + 1) + 1) s1) (LFastF fMode aW F) m') (haccB : LBnd aW nVars)
    (hstkK : LStk d sW aS sp1) (ht0K : LSort d aS t0.toNat) (ht1K : LSort d aS t1.toNat)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid sc)
    (hrel : if aS = 0 then ∀ ival, IsIntHom d ival → s0.toInt * ival t0.toNat + s1.toInt * ival
    t1.toNat = sc * ival tid else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → RealField.ofInt s0.toInt * dagNval d ival rval t0.toNat +
    RealField.ofInt s1.toInt * dagNval d ival rval t1.toNat = RealField.ofInt sc * dagNval d ival
    rval tid) :
    LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 2) m' := by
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
    cert st nVars rB aW stkC (LFastF fMode aW F) m') (haccB : LBnd aW nVars)
    (hstkCK : LStk d stkC aS (sp1 + nr.a1.toNat))
    (hstkCPairs : stkPairs stkC (sp1 + nr.a1.toNat) = stkPairs sW sp1 ++ ((List.range
    nr.a1.toNat).map fun j => (((d.poolForNode tid).getD (nr.a0.toNat + j) 0).toNat, sc))) (hpop :
    LPop d vmT rT scale aS aW0 aW sW sp1 tid sc) (hcase0 : aS = 0 → nr.op = NodeOp.intAdd.toUInt16)
    (hcase1 : aS ≠ 0 → (d.nodeSortExt tid = .int ∧ nr.op = NodeOp.intAdd.toUInt16 ∧ ∀ j <
    nr.a1.toNat, ∀ ck, (d.poolForNode tid)[nr.a0.toNat + j]? = some ck → d.nodeSortExt ck.toNat =
    .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op = NodeOp.realAdd.toUInt16 ∧ ∀ j < nr.a1.toNat, ∀ ck,
    (d.poolForNode tid)[nr.a0.toNat + j]? = some ck → d.nodeSortExt ck.toNat = .real)) : LState d
    p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + nr.a1.toNat) m' := by
  refine ⟨hspP, aW, stkC, haL, hsCL, hm', haccB, hstkCK, ?_⟩
  unfold LCons; unfold LPop at hpop; rw [hstkCPairs]
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hpop ⊢
  · intro ival hih
    rw [sei_app, sei_pool hih sc htL hnr harP (hcase0 has0) ha1Ge hpb, ← Int.add_assoc]; exact hpop
      ival hih
  · intro R _ ival rval hrh; rw [ser_app, ser_pool hrh sc htL hnr harP ha1Ge hpb (hcase1 has0), ←
      Lean.Grind.AddCommMonoid.add_assoc]; exact hpop R ival rval hrh
public theorem rot_stk_mem
    (h : (array (t := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
      bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ region (pS + BitVec.ofNat 64 (8 * nVars) +
      BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ F)) m') :
    LMem p0 pC pW pS in0 cert st nVars rB aW sW F m' := by
  unfold LMem; exact sep_cast h (by ac_rfl)
public theorem rot_acc_mem
    (h : (array (t := i64) pS aW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t
      := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆ region (pS + BitVec.ofNat 64 (8 * nVars) +
      BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆ F)) m') :
    LMem p0 pC pW pS in0 cert st nVars rB aW sW F m' := by
  unfold LMem; exact sep_cast h (by ac_rfl)
public theorem rot_views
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
  exact ⟨sep_cast h (by ac_rfl), sep_cast h (by ac_rfl),
    sep_cast h (by ac_rfl), sep_cast h (by ac_rfl)⟩
public theorem lstate_init {rootBv : BitVec 32} {scBv : BitVec 64} (hcap4 : 4 ≤ rB / 16) (haL :
    aW0.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm2 : (bytes pW st.toBytes ⋆ (bytes p0
    in0 ⋆ bytes pC cert ⋆ array (t := i64) pS aW0 ⋆ array (t := i64) (pS + BitVec.ofNat 64 (8 *
    nVars)) ((sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv) ⋆ region (pS + BitVec.ofNat 64 (8 *
    nVars) + BitVec.ofNat 64 (16 * (rB / 16))) (rB - 16 * (rB / 16)) ⋆
    LFastF fMode aW0 F)) m') (haccB : ∀ w ∈ aW0,
    -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) (hrootK : LSort d aS rootBv.toNat) :
    LState d p0 pC pW pS in0 cert st vmT rootBv.toNat scBv.toInt nVars aS rB aW0 fMode F 1 m' := by
  have hrt : (BitVec.setWidth 64 rootBv).toNat = rootBv.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans rootBv.isLt (by decide))]
  have hsp0 : stkPairs ((sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv) 1 =
      [(rootBv.toNat, scBv.toInt)] := by
    simpa [stkPairs, hrt] using sp_p1 (sW := sW) (sp := 0) (sCp := rB / 16)
      (t0 := BitVec.setWidth 64 rootBv) (s0 := scBv) (by omega) hsL
  refine ⟨by omega, aW0, (sW.set 0 (BitVec.setWidth 64 rootBv)).set 1 scBv, haL, by simp [hsL],
    by unfold LMem; exact sep_cast hm2 (by ac_rfl), fun v hv => haccB _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _), fun i hi => ?_, ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rw [Nat.mul_zero, gd_ne _ 1 0 _ _ (by decide), gd_eq _ 0 _ _ (by omega), hrt]
    exact hrootK
  · unfold LCons; rw [hsp0]
    by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
    · intro _ _; simp [stkEvalInt]
    · intro _ _ _ _ _; simp [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero]
public theorem lpop_of_cons {sp : Nat} (hspEq : sp = sp1 + 1) (htid32 : tid = (sW.getD (2 * sp1)
    0#64).toNat) (hcons : LCons d vmT rT scale aS aW0 aW sW sp) : LPop d vmT rT scale aS aW0 aW sW
    sp1 tid (sW.getD (2 * sp1 + 1) 0#64).toInt := by
  unfold LPop; unfold LCons at hcons; rw [hspEq, sp_succ] at hcons
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte] at hcons ⊢
  · intro ival hih; have hc := hcons ival hih; rw [sei_app] at hc
    simp only [stkEvalInt, Int.add_zero] at hc; rw [← Int.add_assoc] at hc; rwa [htid32]
  · intro R _ ival rval hrh; have hc := hcons R ival rval hrh; rw [ser_app] at hc
    simp only [stkEvalReal, Lean.Grind.AddCommMonoid.add_zero] at hc
    rw [← Lean.Grind.AddCommMonoid.add_assoc] at hc; rwa [htid32]
public theorem lstate_exit {Q : Post [i64]} {sp : Val i64}
    (hfit : (pS + BitVec.ofNat 64 (8 * nVars)).toNat + rB < 2 ^ 64)
    (hS : LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F sp.toNat m')
    (hQ : ∀ (r : BitVec 64) (aW' : List (BitVec 64)) (m1 : Mem 64),
      (r = 0#64 ∨ r = 1#64) → aW'.length = nVars →
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW' ⋆ region (pS +
        BitVec.ofNat 64 (8 * nVars)) rB ⋆ LFastF fMode aW' F) m1 →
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
  unfold LMem at hmL
  have hr := uncarve_stk
    (R := bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS accS ⋆
      LFastF fMode accS F)
    (m := m') hfit hsL (sep_cast hmL (by ac_rfl))
  by_cases hsp0 : sp = 0#64 <;> simp only [hsp0, ↓reduceIte]
  · refine hQ 1#64 accS m' (Or.inr rfl) haL (sep_cast hr (by ac_rfl)) fun _ => ⟨?_, ?_⟩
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
  · exact hQ 0#64 accS m' (Or.inl rfl) haL (sep_cast hr (by ac_rfl))
      (fun h => absurd h (by decide))

end LinAccStep
public theorem arity_of_op_ar {raw : CpcNodeRec} {nr : NodeRec} {k : Nat} (hf : (raw.op_ar >>>
    16).toNat = nr.ar.toUInt16.toNat) (hb : ((raw.op_ar >>> (OfNat.ofNat 16 : Val i32)) ==
    BitVec.ofNat 32 k) = true) (hk : k < 2 ^ 32) : (k = 1 → nr.ar = .inline1) ∧ (k = 2 → nr.ar =
    .inline2) ∧ (k = 3 → nr.ar = .pooled) := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hb); change (raw.op_ar >>> 16).toNat =
    (BitVec.ofNat 32 k).toNat at h1; rw [hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h1
  have ha := arityCode_of_toUInt16_toNat h1; exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
public theorem l_cap {pW wlen pS nvS : Val i64} {rB : Nat}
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
private theorem lc_hom {d : DagView} {aS tid : Nat} {sc pv : Int} {asBv : Val i64} (hasEq :
    asBv.toNat = aS) (hpvVal : if asBv = 0#64 then d.nodeSortExt tid = .int ∧ ∀ ival, IsIntHom d
    ival → sc * ival tid = pv else (d.nodeSortExt tid = .int ∧ ∀ ival, IsIntHom d ival → sc * ival
    tid = pv) ∨ (d.nodeSortExt tid = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval :
    Nat → R), IsRealHom d ival rval → RealField.ofInt sc * rval tid = RealField.ofInt pv)) : if aS
    = 0 then ∀ ival, IsIntHom d ival → sc * ival tid = pv else ∀ (R : Type) [RealField R] (ival :
    Nat → Int) (rval : Nat → R), IsRealHom d ival rval → RealField.ofInt sc * dagNval d ival rval
    tid = RealField.ofInt pv := by
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · have hb0 : asBv = 0#64 := BitVec.eq_of_toNat_eq (by rw [hasEq, has0]; rfl)
    simp only [hb0, ↓reduceIte] at hpvVal; exact hpvVal.2
  · have hbNe : asBv ≠ 0#64 := fun h => has0 (by rw [← hasEq, h]; rfl)
    simp only [hbNe, ↓reduceIte] at hpvVal; intro R _ ival rval hrh
    rcases hpvVal with ⟨hsI, hvI⟩ | ⟨hsR, hvR⟩
    · rw [dagNval_int hsI, ← RealField.ofInt_mul, hvI ival hrh.1]
    · rw [dagNval_real hsR, hvR R ival rval hrh]
private theorem lm_rel {d : DagView} {nr : NodeRec} {aS tid other : Nat} {sc pv : Int} {nsc :
    BitVec 64} (htL : tid < d.nNodes) (hnr : d.nodeRec? tid = some nr) (har2 : nr.ar = .inline2)
    (hnsc : nsc.toInt = pv) (hswap : (other = nr.a1.toNat ∧ (if aS = 0 then ∀ ival, IsIntHom d ival
    → sc * ival nr.a0.toNat = pv else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat →
    R), IsRealHom d ival rval → RealField.ofInt sc * dagNval d ival rval nr.a0.toNat =
    RealField.ofInt pv)) ∨ (other = nr.a0.toNat ∧ (if aS = 0 then ∀ ival, IsIntHom d ival → sc *
    ival nr.a1.toNat = pv else ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
    IsRealHom d ival rval → RealField.ofInt sc * dagNval d ival rval nr.a1.toNat = RealField.ofInt
    pv))) (hop0 : aS = 0 → nr.op = NodeOp.intMul.toUInt16) (hop1 : aS ≠ 0 → (d.nodeSortExt tid =
    .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧ d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt
    nr.a1.toNat = .int) ∨ (d.nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧
    d.nodeSortExt nr.a0.toNat = .real ∧ d.nodeSortExt nr.a1.toNat = .real)) : if aS = 0 then ∀
    ival, IsIntHom d ival → nsc.toInt * ival other = sc * ival tid else ∀ (R : Type) [RealField R]
    (ival : Nat → Int) (rval : Nat → R), IsRealHom d ival rval → RealField.ofInt nsc.toInt *
    dagNval d ival rval other = RealField.ofInt sc * dagNval d ival rval tid := by
  by_cases has0 : aS = 0 <;> simp only [has0, ↓reduceIte]
  · intro ival hih; rw [hnsc, (hih.2 tid htL nr hnr).2.2.2.1 har2 (hop0 has0)]
    rcases hswap with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
    · simp only [has0, ↓reduceIte] at hc0; rw [← hc0 ival hih, Int.mul_assoc]
    · simp only [has0, ↓reduceIte] at hc1
      rw [← hc1 ival hih, Int.mul_comm (ival nr.a0.toNat), Int.mul_assoc]
  · intro R _ ival rval hrh; rw [hnsc]
    have hmulN : dagNval d ival rval tid = dagNval d ival rval nr.a0.toNat * dagNval d ival rval
      nr.a1.toNat := by
      rcases hop1 has0 with ⟨htI, hoI, h0I, h1I⟩ | ⟨htR, hoR, h0R, h1R⟩
      · rw [dagNval_int htI, dagNval_int h0I, dagNval_int h1I, (hrh.1.2 tid htL nr hnr).2.2.2.1
          har2 hoI, RealField.ofInt_mul]
      · rw [dagNval_real htR, dagNval_real h0R, dagNval_real h1R, (hrh.2.2 tid htL nr
          hnr).2.2.2.2.1 har2 hoR]
    rw [hmulN]
    rcases hswap with ⟨rfl, hc0⟩ | ⟨rfl, hc1⟩
    · simp only [has0, ↓reduceIte] at hc0; rw [← hc0 R ival rval hrh, Lean.Grind.Semiring.mul_assoc]
    · simp only [has0, ↓reduceIte] at hc1
      rw [← hc1 R ival rval hrh, Lean.Grind.CommSemiring.mul_comm (dagNval d ival rval nr.a0.toNat),
        Lean.Grind.Semiring.mul_assoc]
private theorem wp_ld_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hk : wp Γ Q X (k (xs.getD i 0#32)) m) : wp Γ Q X (.load i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (by rw [ha]; exact loadVal_array (t := i32) (by decide) hi hm) ?_
  have hgd : xs.getD i 0#32 = xs[i]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rwa [← hgd]

private theorem wp_st_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem mul4_ofNat {x : Val i64} (hx : 4 * x.toNat < 2 ^ 64) : x * (4 : Val i64) =
    BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq; change (x * 4#64).toNat = _
  rw [BitVec.toNat_mul, show (4#64).toNat = 4 from rfl, BitVec.toNat_ofNat, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]

private theorem bv64_and_le_right (a b : BitVec 64) : (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

public theorem wp_vloop_slow {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {d : DagView} {p0 pC pW pS vmP nvMask sc : Val i64} {tid : Val i32}
    {in0 cert : List UInt8} {st : CpcState} {vmT : List UInt32} {rT : Nat} {scale : Int}
    {nVars aS rB auxVmapOff sp1 : Nat} {aW0 aW sW : List (BitVec 64)} {F : Mem 64 → Prop}
    {h1 h2 h3 : _} {Jm : Cont [i32]}
    (hnvPos : 0 < nVars) (hnvMask : nvMask.toNat = nVars) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16)) (hsp1Le : sp1 ≤ rB / 16)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hvmPtr : vmP = pC + BitVec.ofNat 64 auxVmapOff)
    (hvmBnd : auxVmapOff + 4 * (1 + nVars) ≤ cert.length)
    (hvmapDef : vmT = auxVmapTids (cert.drop auxVmapOff) 1 (nVars - 1))
    (hscrFit : pS.toNat + 8 * nVars < 2 ^ 64)
    (hscLo : -0x10000000000000 < sc.toInt) (hscHi : sc.toInt < 0x10000000000000)
    (hmL : LMem p0 pC pW pS in0 cert st nVars rB aW sW (LFastF none aW F) ml)
    (haccB : LBnd aW nVars) (hstkK1 : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid.toNat sc.toInt) (hret0 : Q (0#64, ()) ml)
    (hJm : ∀ (mv : Val i32) (mlV : Mem 64),
      ((mv = 0#32 ∧ ml = mlV) ∨
       (mv = 1#32 ∧ LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 none F sp1 mlV)) →
      Jm (mv, ()) mlV) :
    wp Γ Q X (.group (sig := [[i32, i64]]) (fun Jv => .cons (fun p => .let_ (Op.mk (.cmp .ult i64
    .bool h1) (Arg.var p.2.1, Arg.var nvMask, ())) fun cLt => .jnz (Arg.var cLt.1) (.group (sig :=
    [[i32, i64]]) (fun _ => .cons (fun q => .jump Jv.1 (Arg.var q.1, Arg.var q.2.1, ())) .nil) fun
    Jv1 => .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var p.2.1, ())) fun vp1 => .let_ (Op.mk (.shl
    i64) (Arg.var vp1.1, Arg.imm 2, ())) fun voff => .call (as := [i64, i64]) (bs := [i64])
    "cpc_aux_rd32" (Arg.var vmP, Arg.var voff.1, ()) fun vt => .let_ (Op.mk (.zext 32 64) (Arg.var
    tid, ())) fun tidZ => .let_ (Op.mk (.cmp .eq i64 .bool h2) (Arg.var vt.1, Arg.var tidZ.1, ()))
    fun ceq => .jnz (Arg.var ceq.1) (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8, ())) fun
    ao0 => .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao0.1, ())) fun ap0 => .load i64 (Arg.var
    ap0.1) fun av => .let_ (Op.mk (.add i64) (Arg.var av, Arg.var sc, ())) fun nv => .let_ (Op.mk
    (.add i64) (Arg.var nv.1, Arg.imm 0xFFFFFFFFFFFFF, ())) fun nvb => .let_ (Op.mk (.cmp .ugt i64
    .bool h3) (Arg.var nvb.1, Arg.imm 0x1FFFFFFFFFFFFE, ())) fun cbd => .jnz (Arg.var cbd.1)
    (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.mul i64) (Arg.var p.2.1, Arg.imm 8, ())) fun ao1 =>
    .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao1.1, ())) fun ap1 => .store (Arg.var nv.1)
    (Arg.var ap1.1) (.jump Jv1.1 (Arg.imm 1, Arg.var nvMask, ())))) (.let_ (Op.mk (.add i64)
    (Arg.var p.2.1, Arg.imm 1, ())) fun vnxt => .jump Jv1.1 (Arg.var p.1, Arg.var vnxt.1, ())))
    (.jump Jm (Arg.var p.1, ()))) .nil) (fun Jv => .jump Jv.1 (Arg.imm 0, Arg.imm 1, ()))) ml := by
  rcases rot_views hmL with ⟨_, hmAccL, hmCertL, _⟩
  refine wp_loop_inv (ts := [i32, i64]) (fun (mv, v, ()) mlV => (mv = 0#32 ∧ 1 ≤ v.toNat ∧ v.toNat
    ≤ nVars ∧ ml = mlV) ∨ (mv = 1#32 ∧ v.toNat = nVars ∧ LState d p0 pC pW pS in0 cert st vmT rT
    scale nVars aS rB aW0 none F sp1 mlV)) (fun (_, v, ()) _ => nVars - v.toNat)
    (fun Jv hJv => by c0_hstraight; exact hJv _ ml (Or.inl ⟨rfl, by decide, hnvPos, rfl⟩)) (fun Jv
    ⟨mv, v, ⟨⟩⟩ mlV hinvV ihV => ?_)
  try dsimp only [Blocks.get]; c0_hstraight; refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => ?_)
  · have hvLt : v.toNat < nVars := by
      dsimp only [Arg.val] at hvLtB
      rw [BitVec.ult, decide_eq_true_eq, hnvMask] at hvLtB; exact hvLtB
    rcases hinvV with ⟨rfl, hv1, _, rfl⟩ | ⟨_, hvEq, _⟩
    · refine wp_join_grp_l1 (fun xs m' => Jv xs m') (fun _ _ h => h) fun _ hJv1 => ?_
      have hoffEq := bv64_shl2_one_add (v := v) (by omega); c0_hstraight
      refine wp_aux32 hAux32 auxVmapOff hmCertL hvmPtr hcertFit
        (by dsimp only [Arg.val]; rw [hoffEq]; omega) ?_
      c0_hstraight; refine wp_jnz_split' (fun hvtEqB => ?_) (fun _ => ?_)
      · c0_hstraight; refine wp_ld_u64 pS v.toNat (by omega) hmAccL
          (by dsimp only [Arg.val]; rw [mul8_ofNat (by omega)]) ?_
        c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hnvBdB => ?_)
        have ⟨hnvLo, hnvHi⟩ := bv64_bounds52_of_ugt_false hnvBdB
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
          hnvLo hnvHi (rot_acc_mem hmAcc') haccB hstkK1 hpop
      · have hv1' : (v + (1 : Val i64)).toNat = v.toNat + 1 := by bv_omega
        c0_hstraight; exact hJv1 _ ml (ihV _ ml (by dsimp only; rw [hv1']; omega)
          (Or.inl ⟨rfl, by rw [hv1']; omega, by rw [hv1']; omega, rfl⟩))
    · omega
  · c0_hfast_nogrp_nobound
    rcases hinvV with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, hS⟩
    · exact hJm 0#32 ml (Or.inl ⟨rfl, rfl⟩)
    · exact hJm 1#32 mlV (Or.inr ⟨rfl, hS⟩)

public theorem wp_vloop_fast {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {d : DagView} {p0 pC pW fscr pS vmP nvMask htMask sc : Val i64} {tid : Val i32}
    {in0 cert : List UInt8} {st : CpcState} {vmT : List UInt32} {rT : Nat} {scale : Int}
    {nVars aS rB auxVmapOff sp1 htCap : Nat} {htWs : List (BitVec 32)}
    {aW0 aW sW : List (BitVec 64)} {F : Mem 64 → Prop} {h1 h2 h3 h4 h5 h6 : _} {Jm : Cont [i32]}
    (_hnvPos : 0 < nVars) (hnvMask : nvMask.toNat = nVars) (hnvLe : nVars ≤ 0x04000001)
    (hhtLo : 16 ≤ htCap) (hhtHi : htCap ≤ 0x1000000) (hhtL : htWs.length = htCap)
    (hhtMask : htMask = BitVec.ofNat 64 (htCap - 1)) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16)) (hsp1Le : sp1 ≤ rB / 16)
    (hcertFit : pC.toNat + cert.length < 2 ^ 64) (hvmPtr : vmP = pC + BitVec.ofNat 64 auxVmapOff)
    (hvmBnd : auxVmapOff + 4 * (1 + nVars) ≤ cert.length)
    (hvmapDef : vmT = auxVmapTids (cert.drop auxVmapOff) 1 (nVars - 1))
    (_hscrFit : pS.toNat + 8 * nVars < 2 ^ 64) (hscLo : -0x10000000000000 < sc.toInt)
    (hscHi : sc.toInt < 0x10000000000000)
    (hmL : LMem p0 pC pW pS in0 cert st nVars rB aW sW (LFastF (some (fscr, htCap, htWs)) aW F) ml)
    (haccB : LBnd aW nVars) (hstkK1 : LStk d sW aS sp1)
    (hpop : LPop d vmT rT scale aS aW0 aW sW sp1 tid.toNat sc.toInt) (hret0 : Q (0#64, ()) ml)
    (hJm : ∀ (mv : Val i32) (mlV : Mem 64),
      ((mv = 0#32 ∧ ml = mlV) ∨ (mv = 1#32 ∧ LState d p0 pC pW pS in0 cert st vmT rT scale
        nVars aS rB aW0 (some (fscr, htCap, htWs)) F sp1 mlV)) → Jm (mv, ()) mlV) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.imm 1056, ())) fun pHt =>
      .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun tz =>
      .let_ (Op.mk (.mul i64) (Arg.var tz.1, Arg.imm 2654435761, ())) fun tm =>
      .let_ (Op.mk (.lshr i64) (Arg.var tm.1, Arg.imm 16, ())) fun ts =>
      .let_ (Op.mk (.and i64) (Arg.var ts.1, Arg.var htMask, ())) fun sl0 =>
      .group (sig := [[i32, i64, i64]]) (fun Jp => .cons (fun q =>
        .let_ (Op.mk (.cmp .ule i64 .bool h1) (Arg.var q.2.2.1, Arg.var htMask, ())) fun cle =>
        .jnz (Arg.var cle.1)
          (.let_ (Op.mk (.mul i64) (Arg.var q.2.1, Arg.imm 4, ())) fun so =>
           .let_ (Op.mk (.add i64) (Arg.var pHt.1, Arg.var so.1, ())) fun sp =>
           .load i32 (Arg.var sp.1) fun hv32 =>
           .let_ (Op.mk (.zext 32 64) (Arg.var hv32, ())) fun hv =>
           .group (sig := [[i32, i64, i64]]) (fun _ => .cons (fun r => .jump Jp.1 (Arg.var r.1,
             Arg.var r.2.1, Arg.var r.2.2.1, ())) .nil) fun Jp1 =>
           .let_ (Op.mk (.cmp .eq i64 .bool h2) (Arg.var hv.1, Arg.imm 0, ())) fun chz =>
           .jnz (Arg.var chz.1)
             (.let_ (Op.mk (.add i64) (Arg.var htMask, Arg.imm 1, ())) fun pEnd =>
              .jump Jp1.1 (Arg.var q.1, Arg.var q.2.1, Arg.var pEnd.1, ()))
             (.group (sig := [[i32, i64, i64]]) (fun _ => .cons (fun r => .jump Jp1.1 (Arg.var r.1,
               Arg.var r.2.1, Arg.var r.2.2.1, ())) .nil) fun Jp2 =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                .let_ (Op.mk (.add i64) (Arg.var q.2.1, Arg.imm 1, ())) fun sn =>
                .let_ (Op.mk (.and i64) (Arg.var sn.1, Arg.var htMask, ())) fun snm =>
                .let_ (Op.mk (.add i64) (Arg.var q.2.2.1, Arg.imm 1, ())) fun pn =>
                .jump Jp2.1 (Arg.var q.1, Arg.var snm.1, Arg.var pn.1, ())) .nil) fun Jelse =>
              .let_ (Op.mk (.cmp .ult i64 .bool h3) (Arg.var hv.1, Arg.var nvMask, ())) fun clt =>
              .jnz (Arg.var clt.1)
                (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var hv.1, ())) fun vp1 =>
                 .let_ (Op.mk (.shl i64) (Arg.var vp1.1, Arg.imm 2, ())) fun voff =>
                 .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                   (Arg.var vmP, Arg.var voff.1, ()) fun vt =>
                 .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun tidZ =>
                 .let_ (Op.mk (.cmp .eq i64 .bool h4) (Arg.var vt.1, Arg.var tidZ.1, ())) fun ceq =>
                 .jnz (Arg.var ceq.1)
                   (.let_ (Op.mk (.mul i64) (Arg.var hv.1, Arg.imm 8, ())) fun ao0 =>
                    .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao0.1, ())) fun ap0 =>
                    .load i64 (Arg.var ap0.1) fun av =>
                    .let_ (Op.mk (.add i64) (Arg.var av, Arg.var sc, ())) fun nv =>
                    .let_ (Op.mk (.add i64) (Arg.var nv.1, Arg.imm 0xFFFFFFFFFFFFF, ())) fun nvb =>
                    .let_ (Op.mk (.cmp .ugt i64 .bool h5)
                      (Arg.var nvb.1, Arg.imm 0x1FFFFFFFFFFFFE, ())) fun cbd =>
                    .jnz (Arg.var cbd.1) (.ret (Arg.imm 0, ()))
                      (.let_ (Op.mk (.mul i64) (Arg.var hv.1, Arg.imm 8, ())) fun ao1 =>
                       .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var ao1.1, ())) fun ap1 =>
                       .store (Arg.var nv.1) (Arg.var ap1.1)
                         (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z0 =>
                          .let_ (Op.mk (.mul i64) (Arg.var z0.1, Arg.imm 8, ())) fun o0 =>
                          .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o0.1, ())) fun p0a =>
                          .load i64 (Arg.var p0a.1) fun nd =>
                          .group (sig := [[]]) (fun _ => .cons (fun _ =>
                            .let_ (Op.mk (.add i64) (Arg.var htMask, Arg.imm 1, ())) fun pEnd =>
                            .jump Jp2.1 (Arg.imm 1, Arg.var q.2.1, Arg.var pEnd.1, ())) .nil)
                            fun Jdir =>
                          .let_ (Op.mk (.cmp .ult i64 .bool h6) (Arg.var nd, Arg.imm 256, ()))
                            fun cnd =>
                          .jnz (Arg.var cnd.1)
                            (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.imm 32, ())) fun pD =>
                             .let_ (Op.mk (.mul i64) (Arg.var nd, Arg.imm 4, ())) fun dOff =>
                             .let_ (Op.mk (.add i64) (Arg.var pD.1, Arg.var dOff.1, ())) fun dAd =>
                             .let_ (Op.mk (.trunc 64 32) (Arg.var hv.1, ())) fun hvT =>
                             .store (Arg.var hvT.1) (Arg.var dAd.1)
                               (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z1 =>
                                .let_ (Op.mk (.mul i64) (Arg.var z1.1, Arg.imm 8, ())) fun o1 =>
                                .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o1.1, ())) fun p0b =>
                                .let_ (Op.mk (.add i64) (Arg.var nd, Arg.imm 1, ())) fun nd1 =>
                                .store (Arg.var nd1.1) (Arg.var p0b.1) (.jump Jdir.1 ())))
                            (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun z2 =>
                             .let_ (Op.mk (.mul i64) (Arg.var z2.1, Arg.imm 8, ())) fun o2 =>
                             .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o2.1, ())) fun pO =>
                             .store (Arg.imm (t := i64) 1) (Arg.var pO.1) (.jump Jdir.1 ())))))
                   (.jump Jelse.1 ())) (.jump Jelse.1 ())))
          (.jump Jm (Arg.var q.1, ()))) .nil)
        (fun Jp => .jump Jp.1 (Arg.imm 0, Arg.var sl0.1, Arg.imm 0, ()))) ml := by
  have hmaskN : htMask.toNat = htCap - 1 := by
    rw [hhtMask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmaskP1 : (htMask + (1 : Val i64)).toNat = htCap := by
    change (htMask + 1#64).toNat = _
    rw [BitVec.toNat_add, hmaskN, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  let stkM : Mem 64 → Prop := array (t := i64) (pS + BitVec.ofNat 64 (8 * nVars)) sW ⋆
    region (pS + BitVec.ofNat 64 (8 * nVars) + BitVec.ofNat 64 (16 * (rB / 16)))
      (rB - 16 * (rB / 16))
  unfold LMem at hmL
  have hmUnp : (LFastF (some (fscr, htCap, htWs)) aW F ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ stkM)) ml :=
    sep_cast hmL (by dsimp (config := { zeta := false }) only [stkM]; ac_rfl)
  rcases sep_lfast_elim hmUnp with ⟨nd0, ovf0, dirty0, hnd0, hovf0, hd0L, hcov0, hmUnp⟩
  let hdr0 : List (BitVec 64) :=
    [BitVec.ofNat 64 nd0, BitVec.ofNat 64 ovf0, BitVec.ofNat 64 (htCap - 1),
     BitVec.ofNat 64 (1056 + 4 * htCap)]
  have hmHt : (array (t := i32) (fscr + 1056#64) htWs ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
      bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆ stkM ⋆ array (t := i64) fscr hdr0 ⋆
      array (t := i32) (fscr + 32#64) dirty0 ⋆ F)) ml := by
    dsimp only [hdr0]; exact sep_cast hmUnp (by ac_rfl)
  have hmCert : (bytes pC cert ⋆ (bytes p0 in0 ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS aW ⋆
      stkM ⋆ array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆
      array (t := i32) (fscr + 1056#64) htWs ⋆ F)) ml := by
    dsimp only [hdr0]; exact sep_cast hmUnp (by ac_rfl)
  have hmAcc : (array (t := i64) pS aW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      stkM ⋆ array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆
      array (t := i32) (fscr + 1056#64) htWs ⋆ F)) ml := by
    dsimp only [hdr0]; exact sep_cast hmUnp (by ac_rfl)
  c0_hstraight
  refine wp_loop_inv (ts := [i32, i64, i64]) (fun (mv, slot, pr, ()) mlV =>
      (mv = 0#32 ∧ slot.toNat < htCap ∧ pr.toNat ≤ htCap ∧ ml = mlV) ∨
      (mv = 1#32 ∧ pr.toNat = htCap ∧ LState d p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0
        (some (fscr, htCap, htWs)) F sp1 mlV)) (fun (_, _, pr, ()) _ => htCap - pr.toNat)
    (fun Jp hJp => by
      c0_hstraight; refine hJp _ ml (Or.inl ⟨rfl, ?_, Nat.zero_le _, rfl⟩)
      exact Nat.lt_of_le_of_lt (bv64_and_le_right _ htMask) (by omega))
    (fun Jp ⟨mv, slot, pr, ⟨⟩⟩ mlV hinvP ihP => ?_)
  try dsimp only [Blocks.get]; c0_hstraight
  refine wp_jnz_split' (fun hprLeB => ?_) (fun _ => ?_)
  · have hprLt : pr.toNat < htCap := by
      dsimp only [Arg.val] at hprLeB; rw [BitVec.ule, decide_eq_true_eq, hmaskN] at hprLeB; omega
    rcases hinvP with ⟨rfl, hslLt, _, rfl⟩ | ⟨_, hprEq, _⟩
    · c0_hstraight; refine wp_ld_u32 (fscr + 1056#64) slot.toNat (by omega) hmHt
        (by dsimp only [Arg.val]; rw [mul4_ofNat (by omega)]; rfl) ?_
      c0_hstraight; refine wp_join_grp_l1 (fun xs m' => Jp xs m') (fun _ _ h => h) fun _ hJp1 => ?_
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hhvNzB => ?_)
      · c0_hstraight; exact hJp1 _ ml (ihP _ ml (by dsimp only; rw [hmaskP1]; omega)
          (Or.inl ⟨rfl, hslLt, by rw [hmaskP1]; exact Nat.le_refl _, rfl⟩))
      · have hhvPos : 1 ≤ (BitVec.setWidth 64 (htWs.getD slot.toNat 0#32)).toNat := by
          have hne : BitVec.setWidth 64 (htWs.getD slot.toNat 0#32) ≠ 0#64 :=
            of_decide_eq_false hhvNzB
          have : (BitVec.setWidth 64 (htWs.getD slot.toNat 0#32)).toNat ≠ 0 :=
            fun hz => hne (BitVec.eq_of_toNat_eq hz)
          omega
        refine wp_join_grp_l1 (fun xs m' => Jp xs m') (fun xs m' h => hJp1 xs m' h) fun _ hJp2 => ?_
        refine wp_join_grp_mem_l1 (fun _ => True) (fun _ _ => by
            c0_hstraight
            have hsnLt : ((slot + (1 : Val i64)) &&& htMask).toNat < htCap := by
              have := bv64_and_le_right (slot + (1 : Val i64)) htMask; omega
            have hpr1 : (pr + (1 : Val i64)).toNat = pr.toNat + 1 := by
              change (pr + 1#64).toNat = _
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hJp2 _ ml (ihP _ ml (by dsimp only; rw [hpr1]; omega)
              (Or.inl ⟨rfl, hsnLt, by rw [hpr1]; omega, rfl⟩)))
          (fun _ hJelse => ?_)
        c0_hstraight; refine wp_jnz_split' (fun hhvLtB => ?_) (fun _ => hJelse () trivial)
        let hvBv : BitVec 64 := BitVec.setWidth 64 (htWs.getD slot.toNat 0#32)
        have hhvLt : hvBv.toNat < nVars := by
          dsimp only [Arg.val] at hhvLtB
          rw [BitVec.ult, decide_eq_true_eq, hnvMask] at hhvLtB; exact hhvLtB
        have hhv8 : 8 * hvBv.toNat < 2 ^ 64 := by
          have : hvBv.toNat < 0x04000001 := Nat.lt_of_lt_of_le hhvLt hnvLe; omega
        have hoffEq := bv64_shl2_one_add (v := hvBv) (by omega)
        c0_hstraight; refine wp_aux32 hAux32 auxVmapOff hmCert hvmPtr hcertFit
          (by dsimp only [Arg.val]; rw [hoffEq]; omega) ?_
        c0_hstraight; refine wp_jnz_split' (fun hvtEqB => ?_) (fun _ => hJelse () trivial)
        c0_hstraight; refine wp_ld_u64 pS hvBv.toNat (by omega) hmAcc
          (by dsimp only [Arg.val]; rw [mul8_ofNat hhv8]) ?_
        c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hnvBdB => ?_)
        have ⟨hnvLo, hnvHi⟩ := bv64_bounds52_of_ugt_false hnvBdB
        c0_hstraight; refine wp_st_u64 pS hvBv.toNat (by omega) hmAcc
          (by dsimp only [Arg.val]; rw [mul8_ofNat hhv8]) fun mA hmA => ?_
        dsimp only [Arg.val] at hmA; let nvBv : BitVec 64 := aW.getD hvBv.toNat 0#64 + sc
        have hmHdr : (array (t := i64) fscr hdr0 ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
            bytes pW st.toBytes ⋆ array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM ⋆
            array (t := i32) (fscr + 32#64) dirty0 ⋆
            array (t := i32) (fscr + 1056#64) htWs ⋆ F)) mA :=
          sep_cast hmA (by dsimp only [nvBv]; ac_rfl)
        c0_hstraight
        refine wp_ld_u64 fscr 0 (by simp [hdr0]) hmHdr (by dsimp only [Arg.val]; simp) ?_
        rw [show hdr0.getD 0 0#64 = BitVec.ofNat 64 nd0 from rfl]
        refine wp_join_grp_l1 (fun _ mD => LMem p0 pC pW pS in0 cert st nVars rB
            (aW.set hvBv.toNat nvBv) sW
            (LFastF (some (fscr, htCap, htWs)) (aW.set hvBv.toNat nvBv) F) mD)
          (fun _ mD hmD => by
            c0_hstraight; apply hJp2
            refine ihP _ mD (by dsimp only; rw [hmaskP1]; omega) (Or.inr ⟨rfl, hmaskP1, ?_⟩)
            have hvmAt : (vmT.getD (hvBv.toNat - 1) 0).toNat = tid.toNat := by
              rw [hvmapDef]; apply vmap_at hhvPos hhvLt
              dsimp only [Arg.val] at hvtEqB; rw [hoffEq] at hvtEqB
              have h1 := congrArg BitVec.toNat (of_decide_eq_true hvtEqB); rwa [zext32_toNat] at h1
            have ⟨havLo, havHi⟩ := haccB hvBv.toNat hhvLt
            exact lstate_var hsp1Le haL hsL hhvPos hhvLt hvmAt
              (add_i64_exact (a := aW.getD hvBv.toNat 0#64) (b := sc) (by omega) (by omega))
              hnvLo hnvHi hmD haccB hstkK1 hpop) (fun _ hJdir => ?_)
        c0_hstraight; refine wp_jnz_split' (fun hndLtB => ?_) (fun _ => ?_)
        · have hndLt : nd0 < 256 := by
            dsimp only [Arg.val] at hndLtB
            rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)] at hndLtB
            exact hndLtB
          have hndN : (BitVec.ofNat 64 nd0).toNat = nd0 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hmDir : (array (t := i32) (fscr + 32#64) dirty0 ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
              bytes pW st.toBytes ⋆ array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM ⋆
              array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆ F)) mA :=
            sep_cast hmA (by dsimp only [nvBv]; ac_rfl)
          c0_hstraight; refine wp_st_u32 (fscr + 32#64) nd0 (by omega) hmDir
            (by dsimp only [Arg.val]; rw [mul4_ofNat (by rw [hndN]; omega), hndN]; rfl)
            fun mD1 hmD1 => ?_
          dsimp only [Arg.val] at hmD1
          have hmHdr1 : (array (t := i64) fscr hdr0 ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆
              bytes pW st.toBytes ⋆ array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM ⋆
              array (t := i32) (fscr + 32#64) (dirty0.set nd0 (BitVec.setWidth 32 hvBv)) ⋆
              array (t := i32) (fscr + 1056#64) htWs ⋆ F)) mD1 := sep_cast hmD1 (by ac_rfl)
          c0_hstraight
          refine wp_st_u64 fscr 0 (by simp [hdr0]) hmHdr1 (by dsimp only [Arg.val]; simp)
            fun mD2 hmD2 => ?_
          dsimp only [Arg.val] at hmD2; c0_hfast_nogrp_nobound; apply hJdir () mD2
          have hset0 : hdr0.set 0 (BitVec.ofNat 64 nd0 + (1 : Val i64)) =
              [BitVec.ofNat 64 (nd0 + 1), BitVec.ofNat 64 ovf0, BitVec.ofNat 64 (htCap - 1),
               BitVec.ofNat 64 (1056 + 4 * htCap)] := by simp [hdr0, List.set, BitVec.ofNat_add]
          have hhvT : BitVec.setWidth 32 hvBv = BitVec.ofNat 32 hvBv.toNat := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [hset0, hhvT] at hmD2
          have hmF : (LFastF (some (fscr, htCap, htWs)) (aW.set hvBv.toNat nvBv) F ⋆
              (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
               array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM)) mD2 :=
            sep_lfast_intro (by omega) hovf0 (by simp [hd0L])
              (lfkDirtyCovers_set_push (by omega)
                (Nat.lt_of_lt_of_le hhvLt (Nat.le_trans hnvLe (by decide))) hcov0)
              (sep_cast hmD2 (by ac_rfl))
          unfold LMem
          exact sep_cast hmF (by dsimp (config := { zeta := false }) only [stkM]; ac_rfl)
        · c0_hstraight
          refine wp_st_u64 fscr 1 (by simp [hdr0]) hmHdr (by dsimp only [Arg.val]; rfl)
            fun mO hmO => ?_
          dsimp only [Arg.val] at hmO; c0_hfast_nogrp_nobound; apply hJdir () mO
          have hset1 : hdr0.set 1 (1 : Val i64) = [BitVec.ofNat 64 nd0, BitVec.ofNat 64 1,
              BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] := rfl
          rw [hset1] at hmO
          have hmO' : (array (t := i64) fscr
                [BitVec.ofNat 64 nd0, BitVec.ofNat 64 1,
                 BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 (1056 + 4 * htCap)] ⋆
              array (t := i32) (fscr + 32#64) dirty0 ⋆
              array (t := i32) (fscr + 1056#64) htWs ⋆ F ⋆
              (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
               array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM)) mO :=
            sep_cast hmO (by ac_rfl)
          have hmF : (LFastF (some (fscr, htCap, htWs)) (aW.set hvBv.toNat nvBv) F ⋆
              (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
               array (t := i64) pS (aW.set hvBv.toNat nvBv) ⋆ stkM)) mO :=
            sep_lfast_intro hnd0 (by decide) hd0L lfkDirtyCovers_set_ovf hmO'
          unfold LMem
          exact sep_cast hmF (by dsimp (config := { zeta := false }) only [stkM]; ac_rfl)
    · omega
  · c0_hfast_nogrp_nobound
    rcases hinvP with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, hS⟩
    · exact hJm 0#32 ml (Or.inl ⟨rfl, rfl⟩)
    · exact hJm 1#32 mlV (Or.inr ⟨rfl, hS⟩)
public theorem wp_st_a0 {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} {p0 pC sB rsP nrAddr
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
  c0_hstraight; refine wp_load_nr_a0_l1 hdag hmIn0 hnid haddr ?_; c0_hstraight
  refine wp_st_u64 sB (2 * idx.toNat) (by omega) hmStk
    (by dsimp only [Arg.val]; rw [hsPE]; exact congrArg (sB + ·) (stk_off_even (by omega))) fun m1
    hm1 => ?_
  dsimp only [Arg.val] at hm1; c0_hstraight
  exact hSc _ m1 (by rw [hsPE]; exact congrArg (sB + ·) (stk_off_odd hoffOk)) hm1
section LinAccNodeHelpers
variable {wfMode : WfMode} {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List
  UInt8} {c : Cert} {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array
  ValidNodeInfo} {st : CpcState} {vmT : List UInt32} {rT nVars aS rB sp1 tid : Nat} {scale : Int}
  {aW0 aW sW : List (BitVec 64)} {fMode : Option (BitVec 64 × Nat × List (BitVec 32))}
  {F : Mem 64 → Prop}
@[expose] public def NormOpOk (d : DagView) (in0 cert : List UInt8) (aS tid : Nat)
    (nr : NodeRec) (normOp : BitVec 32) : Prop :=
  (d.nodeSortExt tid = .int ∧ normOp = (rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32) ∨
  (aS ≠ 0 ∧ d.nodeSortExt tid = .real ∧
    ((nr.op = NodeOp.realNegOp.toUInt16 ∧ normOp = 0x20#32) ∨
     (nr.op = NodeOp.realAdd.toUInt16 ∧ normOp = 0x22#32) ∨
     (nr.op = NodeOp.realSub.toUInt16 ∧ normOp = 0x23#32) ∨
     (nr.op = NodeOp.realMul.toUInt16 ∧ normOp = 0x24#32)))
public theorem norm_op_cases {d : DagView} {tid aS : Nat} {nr : NodeRec}
    {normOp : BitVec 32} {opI opR : NodeOp} {k : Nat}
    (hf : ((rawNodeRec in0 cert tid).op_ar &&& 0xFFFF#32).toNat = nr.op.toNat)
    (hnorm : NormOpOk d in0 cert aS tid nr normOp)
    (hmatch : (normOp == BitVec.ofNat 32 k) = true)
    (hkI : k = opI.toUInt16.toNat) (hkR : (opI = .intNegOp ∧ opR = .realNegOp ∧ k = 0x20) ∨
      (opI = .intAdd ∧ opR = .realAdd ∧ k = 0x22) ∨
      (opI = .intSub ∧ opR = .realSub ∧ k = 0x23) ∨
      (opI = .intMul ∧ opR = .realMul ∧ k = 0x24)) :
    (d.nodeSortExt tid = .int ∧ nr.op = opI.toUInt16) ∨
    (aS ≠ 0 ∧ d.nodeSortExt tid = .real ∧ nr.op = opR.toUInt16) := by
  have hm : normOp.toNat = k := by
    have h1 := congrArg BitVec.toNat (of_decide_eq_true hmatch)
    rcases hkR with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact h1
  rcases hnorm with ⟨htI, rfl⟩ | ⟨hasNe, htR, h4⟩
  · rw [hf, hkI] at hm; exact Or.inl ⟨htI, UInt16.toNat_inj.mp hm⟩
  · rcases h4 with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨ho, rfl⟩ <;>
      rcases hkR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (exfalso; revert hm; decide) | exact Or.inr ⟨hasNe, htR, ho⟩
public theorem lstate_const {mZ : Mem 64} {sc penc : Val i64} {asBv : Val i64} (hnvPos : 0 <
    nVars) (hsp1Le : sp1 ≤ rB / 16) (hasEq : asBv.toNat = aS) (haL : aW.length = nVars) (hsL :
    sW.length = 2 * (rB / 16)) (hpshLt : (penc >>> 1).toNat < 0x20000000000000) (hpLo :
    -0x10000000000000 < ((penc >>> (1 : Nat)).toNat : Int) - 0x10000000000000) (_hpHi : ((penc >>>
    (1 : Nat)).toNat : Int) - 0x10000000000000 < 0x10000000000000)
    (hnvLo : -0x10000000000000 < (aW.getD 0 0#64 +
      ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))).toInt)
    (hnvHi : (aW.getD 0 0#64 +
      ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))).toInt <
      0x10000000000000)
    (hmZ : LMem p0 pC pW pS in0 cert st nVars rB (aW.set 0 (aW.getD 0 0#64 +
      ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)))) sW
      (LFastF fMode aW F) mZ)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) (hpvVal : let pv : Int :=
    ((penc >>> 1).toNat : Int) - 0x10000000000000; if asBv = 0#64 then (⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → sc.toInt * ival tid = pv else
    ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival → sc.toInt * ival tid
    = pv) ∨ ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ ∀ (R : Type) [RealField R] (ival : Nat →
    Int) (rval : Nat → R), IsRealHom ⟨p, c⟩ ival rval → RealField.ofInt sc.toInt * rval tid =
    RealField.ofInt pv)) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F sp1 mZ := by
  let pv : Int := ((penc >>> 1).toNat : Int) - 0x10000000000000
  have hprodBv : ((penc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt =
      pv := by
    change ((penc >>> (1 : Nat)) - 0x10000000000000#64).toInt = _
    exact sub_off_i64 hpshLt
  have ha0B := haccB 0 hnvPos; have _ := _hpHi
  exact lstate_zero hnvPos hsp1Le haL hsL
    (by rw [add_i64_exact (by rw [hprodBv]; omega) (by rw [hprodBv]; omega), hprodBv])
    hnvLo hnvHi hmZ haccB hstkK1 hpop (lc_hom hasEq hpvVal)
public theorem lstate_bin {m4 : Mem 64} {nr : NodeRec} {sc sc1 : BitVec 64}
    (isSub : Bool) (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htL : tid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr)
    (har2 : nr.ar = .inline2)
    (hopBin :
      ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧
        nr.op = (if isSub then NodeOp.intSub else NodeOp.intAdd).toUInt16) ∨
      (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧
        nr.op = (if isSub then NodeOp.realSub else NodeOp.realAdd).toUInt16))
    (hsc1 : sc1.toInt = if isSub then -sc.toInt else sc.toInt)
    (hsp2Le : sp1 + 2 ≤ rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16))
    (hm4 : LMem p0 pC pW pS in0 cert st nVars rB aW ((((sW.set (2 * sp1) (BitVec.setWidth 64
      (rawNodeRec in0 cert tid).a0)).set (2 * sp1 + 1) sc).set (2 * (sp1 + 1)) (BitVec.setWidth 64
      (rawNodeRec in0 cert tid).a1)).set (2 * (sp1 + 1) + 1) sc1) (LFastF fMode aW F) m4)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 2) m4 := by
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
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hopBin ⊢
    · rcases hopBin with ⟨htI, ho⟩ | ⟨hasNe, htR, ho⟩
      · exact Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inl ho)⟩
      · exact Or.inr ⟨hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inl ho)⟩
    · rcases hopBin with ⟨htI, ho⟩ | ⟨hasNe, htR, ho⟩
      · exact Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inr (Or.inl ho))⟩
      · exact Or.inr ⟨hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inr (Or.inl ho))⟩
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
public theorem lstate_unary {m2 : Mem 64} {nr : NodeRec} {sc sc0 : BitVec 64} (isToReal : Bool)
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd) (htL : tid < (⟨p, c⟩ :
    DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr) (har1 : nr.ar = .inline1)
    (hsp1Lt : sp1 < rB / 16) (haL : aW.length = nVars) (hsL : sW.length = 2 * (rB / 16)) (hm2 :
    LMem p0 pC pW pS in0 cert st nVars rB aW ((sW.set (2 * sp1) (BitVec.setWidth 64 (rawNodeRec in0
    cert tid).a0)).set (2 * sp1 + 1) sc0) (LFastF fMode aW F) m2) (haccB : LBnd aW nVars)
    (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) (hmode : if isToReal then
    aS ≠ 0 ∧ nr.op = NodeOp.toReal.toUInt16 ∧ sc0 = sc else sc0.toInt = -sc.toInt ∧ (((⟨p, c⟩ :
    DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intNegOp.toUInt16) ∨ (aS ≠ 0 ∧ (⟨p, c⟩ :
    DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realNegOp.toUInt16))) : LState ⟨p, c⟩ p0 pC
    pW pS in0 cert st vmT rT scale nVars aS rB aW0 fMode F (sp1 + 1) m2 := by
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
public theorem lstate_mul {m2 : Mem 64} {nr : NodeRec}
    {sc nenc : Val i64} {asBv : Val i64} (isC1 : Bool)
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htL : tid < (⟨p, c⟩ : DagView).nNodes) (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr)
    (har2 : nr.ar = .inline2) (hasEq : asBv.toNat = aS)
    (hopMul : ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16) ∨
      (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16))
    (hchLt : nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ nr.a1.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnSh : (nenc >>> 1).toNat < 0x20000000000000)
    (hnV : let ch := if isC1 then nr.a1.toNat else nr.a0.toNat
      let pv : Int := ((nenc >>> 1).toNat : Int) - 0x10000000000000
      if asBv = 0#64 then (⟨p, c⟩ : DagView).nodeSortExt ch = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival →
        sc.toInt * ival ch = pv
      else ((⟨p, c⟩ : DagView).nodeSortExt ch = .int ∧ ∀ ival, IsIntHom ⟨p, c⟩ ival →
        sc.toInt * ival ch = pv) ∨ ((⟨p, c⟩ : DagView).nodeSortExt ch = .real ∧ ∀ (R : Type)
        [RealField R] (ival : Nat → Int) (rval : Nat → R), IsRealHom ⟨p, c⟩ ival rval →
        RealField.ofInt sc.toInt * rval ch = RealField.ofInt pv))
    (hsp1Lt : sp1 < rB / 16) (haL : aW.length = nVars)
    (hsL : sW.length = 2 * (rB / 16))
    (hm2 : LMem p0 pC pW pS in0 cert st nVars rB aW ((sW.set (2 * sp1) (BitVec.setWidth 64 (if isC1
      then (rawNodeRec in0 cert tid).a0 else (rawNodeRec in0 cert tid).a1))).set (2 * sp1 + 1)
      ((nenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64))) (LFastF fMode aW F) m2)
    (haccB : LBnd aW nVars) (hstkK1 : LStk ⟨p, c⟩ sW aS sp1)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1 tid sc.toInt) :
    LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT
      rT scale nVars aS rB aW0 fMode F (sp1 + 1) m2 := by
  have hfNr := raw_opar_nat hctx htL hnr; have htNr := dag_arith_typ hctx htL hnr
  have ha0Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0).toNat = nr.a0.toNat := by
    rw [hfNr.1, zext32_toNat]; rfl
  have ha1Z : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a1).toNat = nr.a1.toNat := by
    rw [hfNr.2.1, zext32_toNat]; rfl
  have hnscEq : ((nenc >>> (OfNat.ofNat 1 : Val i64)) - (4503599627370496 : Val i64)).toInt =
      ((nenc >>> 1).toNat : Int) - 0x10000000000000 := by
    change ((nenc >>> (1 : Nat)) - 0x10000000000000#64).toInt = _
    exact sub_off_i64 hnSh
  have hopMulFull : ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int) ∨
      (aS ≠ 0 ∧ (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .real ∧
      (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .real) := by
    rcases hopMul with ⟨htI, ho⟩ | ⟨hasNe, htR, ho⟩
    · exact Or.inl ⟨htI, ho, (htNr.2.2.1 har2).1 (Or.inr (Or.inr ho))⟩
    · exact Or.inr ⟨hasNe, htR, ho, (htNr.2.2.1 har2).2 (Or.inr (Or.inr ho))⟩
  have hop0 : aS = 0 → nr.op = NodeOp.intMul.toUInt16 := fun has0 => by
    rcases hopMulFull with ⟨_, ho, _⟩ | ⟨hne, _⟩
    · exact ho
    · exact absurd has0 hne
  have hop1 : aS ≠ 0 →
      ((⟨p, c⟩ : DagView).nodeSortExt tid = .int ∧ nr.op = NodeOp.intMul.toUInt16 ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .int ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .int) ∨
      ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op = NodeOp.realMul.toUInt16 ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat = .real ∧
        (⟨p, c⟩ : DagView).nodeSortExt nr.a1.toNat = .real) := fun _ => by
    rcases hopMulFull with ⟨htI, ho, h01⟩ | ⟨_, htR, ho, h01⟩
    · exact Or.inl ⟨htI, ho, h01⟩
    · exact Or.inr ⟨htR, ho, h01⟩
  cases isC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnV hm2
  · refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha1Z]; refine ⟨hchLt.2, ?_⟩
          rcases hopMulFull with ⟨_, _, _, h1I⟩ | ⟨hasNe, _, _, _, h1R⟩
          · by_cases has0 : aS = 0 <;> simp [has0, h1I]
          · simp [hasNe, h1R]) hpop ?_
    rw [ha1Z]; exact lm_rel htL hnr har2 hnscEq (Or.inl ⟨rfl, lc_hom hasEq hnV⟩) hop0 hop1
  · refine lstate_push1 hsp1Lt haL hsL hm2 haccB hstkK1
      (by rw [ha0Z]; refine ⟨hchLt.1, ?_⟩
          rcases hopMulFull with ⟨_, _, h0I, _⟩ | ⟨hasNe, _, _, h0R, _⟩
          · by_cases has0 : aS = 0 <;> simp [has0, h0I]
          · simp [hasNe, h0R]) hpop ?_
    rw [ha0Z]; exact lm_rel htL hnr har2 hnscEq (Or.inr ⟨rfl, lc_hom hasEq hnV⟩) hop0 hop1
public theorem wp_ploop {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64} (hRd32 : Γ.Has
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
    in0 cert st nVars rB aW sW (LFastF fMode aW F) ml) (haccB : LBnd aW nVars)
    (hstkK1 : LStk ⟨p, c⟩ sW aS sp1Bv.toNat)
    (hpop : LPop ⟨p, c⟩ vmT rT scale aS aW0 aW sW sp1Bv.toNat tid sc.toInt) (hopCase :
    (aS = 0 → nr.op = NodeOp.intAdd.toUInt16) ∧ (aS ≠ 0 → ((⟨p, c⟩ : DagView).nodeSortExt tid =
    .int ∧ nr.op = NodeOp.intAdd.toUInt16) ∨ ((⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ nr.op =
    NodeOp.realAdd.toUInt16))) (hJs3 : ∀ x m', LState ⟨p, c⟩ p0 pC pW pS in0 cert st vmT rT scale
    nVars aS rB aW0 fMode F x.toNat m' → Js3 (x, ()) m') :
    wp Γ Q X (.group (sig := [[i64, i32]]) (fun Jk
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
      stkC (LFastF fMode aW F) mlK ∧ LStk d stkC aS spC.toNat ∧
      stkPairs stkC spC.toNat = stkPairs sW sp1Bv.toNat ++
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
  c0_hstraight; refine wp_load_nr_a1_l1 hctx.1 hmDK (nid := tid) (by rw [hnbEq]; exact htL)
    (by dsimp only [Arg.val]; rw [haddr]; rfl) ?_
  c0_hstraight; refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => ?_)
  · have hkLt : kC.toNat < nr.a1.toNat := by
      dsimp only [Arg.val] at hkLtB
      rw [hfNr.2.1, BitVec.ult, decide_eq_true_eq, UInt32.toNat_toBitVec] at hkLtB; exact hkLtB
    c0_hstraight
    refine wp_load_nr_a0_l1 hctx.1 hmDK (nid := tid) (by rw [hnbEq]; exact htL) haddr ?_
    have ha0kEq : (BitVec.setWidth 64 (rawNodeRec in0 cert tid).a0 + BitVec.setWidth 64 kC).toNat =
      nr.a0.toNat + kC.toNat := by
      have := nr.a0.toNat_lt; have := kC.isLt
      rw [hfNr.1, BitVec.toNat_add, zext32_toNat, zext32_toNat, UInt32.toNat_toBitVec,
        Nat.mod_eq_of_lt (by omega)]
    c0_hstraight; refine wp_pool_u32 (nid := tid) hRd32 hctx hmDK hpbase
      (by dsimp only [Arg.val]; rw [ha0kEq]; omega) ?_
    c0_hstraight; refine wp_st_u64 sB (2 * spC.toNat) (by omega) hmStkK
      (stk_addr_even hsPE (by omega)) fun mK1 hmK1 => ?_
    dsimp only [Arg.val] at hmK1; c0_hstraight; refine wp_st_u64 sB (2 * spC.toNat + 1)
      (by rw [List.length_set]; omega) hmK1 (stk_addr_odd hsPE (by omega)) fun mK2 hmK2 => ?_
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
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
