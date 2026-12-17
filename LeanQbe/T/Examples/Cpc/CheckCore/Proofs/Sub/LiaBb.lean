/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit

/-!
# LIA Branch-and-Bound (`subLia`, `flags = 0`) WP Proofs (`Cpc.CheckCore.Proofs.Sub.LiaBb`)

FrameCalc WP proofs (`<= std3`, `set_option framecalc.check true`) for `cpc_match_bb_path_bound`,
`cpc_check_bb_leaf`, and `cpc_check_sub_lia_bb`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
/-! ## 1. `CPC_MAX_SUB_COUNT`-Aligned Helper Contracts (`0x04000000`) -/
/-- `cpcMatchBbPathBoundSpec` with `nVars.toNat ≤ 0x04000000` (`CPC_MAX_SUB_COUNT`). -/
@[expose] public def cpcMatchBbPathBoundCapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pathPtr, depth, vmapPtr, nVars, hypPtr, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (vmapOff hypOff : Nat)
      (hypBs : List UInt8) (h : Linarith.LinHyp)
      (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool)) (F : Mem 64 → Prop),
      certPtr.toNat + cert.length < 2 ^ 64 ∧ pathPtr.toNat + 8 * pathWs.length < 2 ^ 64 ∧
      depth.toNat ≤ 32 ∧ 3 * depth.toNat ≤ pathWs.length ∧
      0 < nVars.toNat ∧ nVars.toNat ≤ 67108864 ∧ vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧ hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      hypOff + hypBs.length ≤ cert.length ∧ hypBs = (cert.drop hypOff).take hypBs.length ∧
      decodeOneLfkHyp? hypBs = some h ∧ path = ((List.range depth.toNat).map fun i =>
        ((pathWs.getD (3 * i) 0#64).toNat,
         (pathWs.getD (3 * i + 1) 0#64).toInt,
         (pathWs.getD (3 * i + 2) 0#64) != 0#64)) ∧
      (∀ d < depth.toNat,
        pathWs.getD (3 * d + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * d + 2) 0#64 = 1#64) ∧
      (bytes certPtr cert ⋆ array (t := i64) pathPtr pathWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 (nVars.toNat - 1)
          bbPathBoundMatchesHyp vmapTids path h) →
        Q (r, ()) m

/-- `cpcValidateVmapSpec` with `nVars.toNat ≤ 67108865` (`CPC_MAX_SUB_COUNT + 1`). -/
@[expose] public def cpcValidateVmapCapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, vmapPtr, nVars, startIdx, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState) (vmapOff : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      startIdx.toNat ≤ nVars.toNat ∧ nVars.toNat ≤ 67108865 ∧ arithSort.toNat ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) startIdx.toNat
              (nVars.toNat - startIdx.toNat),
            vt.toNat < d.nNodes ∧
            (if arithSort = 0#64 then d.nodeSortExt vt.toNat = .int
             else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real)) →
        Q (r, ()) m

/-! ## 2. Shared Arithmetic, Bit-Packing & C0 Stepper Helpers -/

local fc_recipe! bb_st (hm) := "
  fsteps_straight; first
  | refine wp_load_state_0 $hm rfl ?_
  | refine wp_load_state_u64 16 $hm (congrArg (_ + ·) rfl) (by decide)
      (CpcState.slice_cert_ptr _) ?_
  | refine wp_load_state_u64 40 $hm (congrArg (_ + ·) rfl) (by decide)
      (CpcState.slice_work_len _) ?_
  | refine wp_load_state_u64 72 $hm (congrArg (_ + ·) rfl) (by decide)
      (CpcState.slice_scratch_off _) ?_
  | refine wp_load_state_u32 108 $hm (congrArg (_ + ·) rfl) (by decide)
      (CpcState.slice_total_nodes _) ?_"
local fc_recipe! bb_ch (ch hm) := "
  fsteps_straight; first
  | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl) ($ch).toBytes_length (by decide)
      ($ch).slice_n_sorts_x ?_
  | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl) ($ch).toBytes_length (by decide)
      ($ch).slice_n_syms_x ?_
  | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl) ($ch).toBytes_length (by decide)
      ($ch).slice_n_nodes_x ?_
  | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl) ($ch).toBytes_length (by decide)
      ($ch).slice_n_pool_x ?_
  | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl) ($ch).toBytes_length (by decide)
      ($ch).slice_n_lit_x ?_
  | refine wp_load_hdr64_u32 44 $hm (congrArg (_ + ·) rfl) ($ch).toBytes_length (by decide)
      ($ch).slice_aux_bytes ?_"
local fc_recipe! bb_ph (ph hm) := "
  fsteps_straight; first
  | refine wp_load_hdr64_u32 8 $hm (congrArg (_ + ·) rfl) ($ph).toBytes_length (by decide)
      ($ph).slice_n_sorts ?_
  | refine wp_load_hdr64_u32 12 $hm (congrArg (_ + ·) rfl) ($ph).toBytes_length (by decide)
      ($ph).slice_n_syms ?_
  | refine wp_load_hdr64_u32 16 $hm (congrArg (_ + ·) rfl) ($ph).toBytes_length (by decide)
      ($ph).slice_n_nodes ?_
  | refine wp_load_hdr64_u32 20 $hm (congrArg (_ + ·) rfl) ($ph).toBytes_length (by decide)
      ($ph).slice_n_pool ?_
  | refine wp_load_hdr64_u32 24 $hm (congrArg (_ + ·) rfl) ($ph).toBytes_length (by decide)
      ($ph).slice_n_lit ?_"
local fc_recipe! bb_sh (sh hm) := "
  fsteps_straight; first
  | refine wp_load_bytes_zero rfl (by decide) $hm rfl (by rw [($sh).toBytes_length]; decide)
      (by rw [($sh).toBytes_length]; decide) ($sh).slice_opc_flags ?_
  | refine wp_load_bytes_off 8 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
      (by rw [($sh).toBytes_length]; decide) (by rw [($sh).toBytes_length]; decide)
      ($sh).slice_n_prem ?_
  | refine wp_load_bytes_off 12 rfl (by decide) $hm (by first | rfl | exact congrArg (_ + ·) rfl)
      (by rw [($sh).toBytes_length]; decide) (by rw [($sh).toBytes_length]; decide)
      ($sh).slice_n_arg ?_"
local fc_recipe! bb_guard_t (e h) := "
  fsteps_straight
  refine wp_jnz_split' (fun $h => ?_) (fun _ => by fsteps_straight; exact $e)"

private theorem bb_bv64_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]
private theorem bb_add_le_of_le_sub {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c - a) : a + b ≤ c :=
  Nat.add_comm b a ▸ Nat.add_le_of_le_sub ha hb
private theorem bb_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le' h
private theorem bb_sub_lt_succ {n a : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem bb_eq_of_lt_succ {i j : Nat} (h1 : i < j + 1) (h2 : ¬ i < j) : i = j :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem bb_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem bb_mul8_add8_le {base n len i : Nat} (h : base + 8 * n ≤ len) (hi : i < n) :
    base + 8 * i + 8 ≤ len := by
  rw [Nat.add_assoc, show 8 * i + 8 = 8 * (i + 1) from (Nat.mul_add 8 i 1).symm]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) base) h
private theorem bb_3d_lt_len {d r len : Nat} (hd : d < len) (hr : r ≤ 2) : 3 * d + r < 3 * len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hr) _)
    (show 3 * d + 3 ≤ 3 * len from Nat.mul_succ 3 d ▸ Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hd))
private theorem bb_3d_lt {d r : Nat} (hd : d < 32) (hr : r ≤ 2) : 3 * d + r < 96 :=
  bb_3d_lt_len hd hr
private theorem bb_3d_ne {k d r : Nat} (hk : k < d) (hr : r ≤ 2) :
    3 * k + r ≠ 3 * d ∧ 3 * k + r ≠ 3 * d + 1 ∧ 3 * k + r ≠ 3 * d + 2 := by
  have h0 : 3 * k + r < 3 * d := bb_3d_lt_len hk hr
  exact ⟨Nat.ne_of_lt h0, Nat.ne_of_lt (Nat.lt_succ_of_lt h0),
    Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt h0))⟩
private theorem bb_bv64_mul8_ofNat {x : BitVec 64} (hx : x.toNat < 96) :
    x * (8 : Val i64) = BitVec.ofNat 64 (8 * x.toNat) := BitVec.eq_of_toNat_eq (by
  have h8 : x.toNat * 8 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by decide)) (by decide)
  rw [bb_bv64_mul_small h8, BitVec.toNat_ofNat, Nat.mul_comm 8 x.toNat, Nat.mod_eq_of_lt h8]; rfl)
private theorem bb_d3_mul8_eqs {P : Prop} (base d : BitVec 64) (hd : d.toNat < 32)
    (hk : base + (d * (3 : Val i64)) * (8 : Val i64) = base + BitVec.ofNat 64 (8 * (3 * d.toNat)) →
      base + (d * (3 : Val i64) + (1 : Val i64)) * (8 : Val i64) =
        base + BitVec.ofNat 64 (8 * (3 * d.toNat + 1)) →
      base + (d * (3 : Val i64) + (2 : Val i64)) * (8 : Val i64) =
        base + BitVec.ofNat 64 (8 * (3 * d.toNat + 2)) → P) : P := by
  have hm3 : (d * (3 : Val i64)).toNat = 3 * d.toNat := by
    rw [bb_bv64_mul_small (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hd (by decide)) (by decide)),
      Nat.mul_comm 3 d.toNat]; rfl
  have hm3L : 3 * d.toNat < 96 := Nat.mul_lt_mul_of_pos_left hd (by decide)
  have ha1 : (d * (3 : Val i64) + (1 : Val i64)).toNat = 3 * d.toNat + 1 := by
    rw [cpc_bv64_add_small (by rw [hm3]; exact Nat.lt_trans hm3L (by decide)) (by decide), hm3]; rfl
  have ha2 : (d * (3 : Val i64) + (2 : Val i64)).toNat = 3 * d.toNat + 2 := by
    rw [cpc_bv64_add_small (by rw [hm3]; exact Nat.lt_trans hm3L (by decide)) (by decide), hm3]; rfl
  exact hk (congrArg _ (by rw [bb_bv64_mul8_ofNat (hm3.symm ▸ hm3L), hm3]))
    (congrArg _ (by rw [bb_bv64_mul8_ofNat (ha1.symm ▸ bb_3d_lt hd (by decide)), ha1]))
    (congrArg _ (by rw [bb_bv64_mul8_ofNat (ha2.symm ▸ bb_3d_lt hd (by decide)), ha2]))
private theorem wp_load_arr64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {ptr : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m) (hi : idx < xs.length)
    (hptr : ptr.val = base + BitVec.ofNat 64 (8 * idx)) (hk : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (.load i64 ptr k) m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hk
  exact FC.C0Stepper.wp_load_of Γ Q X i64 ptr k m (xs[idx]'hi)
    (hptr ▸ loadVal_array (t := i64) (by decide) hi hm) hk
private theorem wp_store_arr64_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) base xs ⋆ R) m) (hi : idx < xs.length)
    (hval : val.val = w) (hptr : ptr.val = base + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) base (xs.set idx w) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m := by
  rw [wp_store]; subst hval; exact store_array_step base idx val.val (by decide) hi hm hptr hcont
private theorem wp_call_rd_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} {byteOff qN : Nat} {R : Mem 64 → Prop}
    (hsub : a0.val = base + BitVec.ofNat 64 byteOff) (hoff : a1.val.toNat = qN)
    (hfit : base.toNat + bs.length < 2 ^ 64) (hlen : byteOff + 8 * qN + 8 ≤ bs.length)
    (hm : (bytes base bs ⋆ R) m) (hk : wp Γ Q X (k (u64AtByteOff bs byteOff qN, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_rd_u64" (a0, a1, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd
  refine ⟨base, bs, byteOff, R, hsub, hfit, by rw [hoff]; exact hlen, hm, ?_⟩; rwa [hoff]

/-! ## 3. `cpc_match_bb_path_bound_wp` (`11`) -/

private theorem decodeOneLfkHyp_ge8 {hypBs : List UInt8} {h : Linarith.LinHyp}
    (hdec : decodeOneLfkHyp? hypBs = some h) : 8 ≤ hypBs.length := by
  unfold decodeOneLfkHyp? at hdec; by_cases hlt : hypBs.length < 8
  · simp [hlt] at hdec
  · exact Nat.le_of_not_lt hlt
private theorem decodeOneLfkHyp_le2 {cert hypBs : List UInt8} {hypOff : Nat} {h : Linarith.LinHyp}
    (hslice : hypBs = (cert.drop hypOff).take hypBs.length)
    (hdec : decodeOneLfkHyp? hypBs = some h) (hkind : (auxRd64 cert hypOff).toNat % 256 = 0)
    (hnt : (auxRd64 cert hypOff).toNat / 256 = 2) :
    40 ≤ hypBs.length ∧ h = ⟨.le,
      [⟨(auxRd64 cert (hypOff + 8)).toNat, (auxRd64 cert (hypOff + 16)).toInt⟩,
       ⟨(auxRd64 cert (hypOff + 24)).toNat, (auxRd64 cert (hypOff + 32)).toInt⟩]⟩ := by
  have h8 := decodeOneLfkHyp_ge8 hdec
  have hrd : ∀ off, off + 8 ≤ hypBs.length → auxRd64 hypBs off = auxRd64 cert (hypOff + off) :=
    fun off hoff => by conv => lhs; rw [hslice]; rw [auxRd64_take hoff, auxRd64_drop]
  unfold decodeOneLfkHyp? at hdec
  simp only [Nat.not_lt.mpr h8, ↓reduceIte,
    show auxRd64 hypBs 0 = auxRd64 cert hypOff by simpa only [Nat.add_zero] using hrd 0 h8,
    hkind, Linarith.decodeKind, hnt] at hdec
  by_cases h40 : 8 * (1 + 2 * 2) ≤ hypBs.length
  · simp only [h40, ↓reduceIte, Option.some.injEq] at hdec; refine ⟨h40, ?_⟩; rw [← hdec]
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons,
      List.nil_append]
    rw [hrd 8 (Nat.le_trans (by decide) h40), hrd 16 (Nat.le_trans (by decide) h40),
      hrd 24 (Nat.le_trans (by decide) h40), hrd 32 h40]; rfl
  · simp [h40] at hdec
private theorem auxVmapTids_getD_toNat (cert : List UInt8) (vmapOff nVars vIdx : Nat)
    (hv1 : 1 ≤ vIdx) (hvLt : vIdx < nVars) :
    ((auxVmapTids (cert.drop vmapOff) 1 (nVars - 1)).getD (vIdx - 1) 0).toNat =
      (auxRd32 cert (vmapOff + 4 * (1 + vIdx))).toNat := by
  unfold auxVmapTids
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.sub_lt_sub_right hv1
    hvLt), Option.map_some, Option.getD_some, auxRd32_drop, show 1 + 1 + (vIdx - 1) = 1 + vIdx by
    rw [Nat.add_assoc, Nat.add_comm 1 (vIdx - 1), Nat.sub_add_cancel hv1]]
  exact Nat.mod_eq_of_lt (auxRd32_lt _ _)
private theorem auxVmapTids_length (bs : List UInt8) (startIdx count : Nat) :
    (auxVmapTids bs startIdx count).length = count := by simp [auxVmapTids]
private theorem bb_path_match_close {cert : List UInt8} {pathWs : List (BitVec 64)}
    {path : List (Nat × Int × Bool)} {vmapOff nVars depth d : Nat}
    {varIdx varC cstC : BitVec 64} {h : Linarith.LinHyp}
    (hv1 : 1 ≤ varIdx.toNat) (hvLt : varIdx.toNat < nVars) (hdLt : d < depth)
    (hpath : path = ((List.range depth).map fun i =>
      ((pathWs.getD (3 * i) 0#64).toNat,
       (pathWs.getD (3 * i + 1) 0#64).toInt,
       (pathWs.getD (3 * i + 2) 0#64) != 0#64)))
    (hh : h = ⟨.le, [⟨varIdx.toNat, varC.toInt⟩, ⟨0, cstC.toInt⟩]⟩ ∨
      h = ⟨.le, [⟨0, cstC.toInt⟩, ⟨varIdx.toNat, varC.toInt⟩]⟩)
    (hpv : (pathWs.getD (3 * d) 0#64).toNat =
      (auxRd32 cert (vmapOff + 4 * (1 + varIdx.toNat))).toNat)
    (hpkLo : -0x20000000000000 < (pathWs.getD (3 * d + 1) 0#64).toInt)
    (hpkHi : (pathWs.getD (3 * d + 1) 0#64).toInt < 0x20000000000000)
    (hdir :
      (pathWs.getD (3 * d + 2) 0#64 = 0#64 ∧ varC = 1#64 ∧
        cstC = -(pathWs.getD (3 * d + 1) 0#64)) ∨
      (pathWs.getD (3 * d + 2) 0#64 = 1#64 ∧ varC = -1#64 ∧
        cstC = pathWs.getD (3 * d + 1) 0#64)) :
    bbPathBoundMatchesHyp (auxVmapTids (cert.drop vmapOff) 1 (nVars - 1)) path h := by
  refine ⟨varIdx.toNat, varC.toInt, cstC.toInt, hv1,
    by rw [auxVmapTids_length]; exact Nat.le_sub_one_of_lt hvLt, hh, ?_⟩
  dsimp only; rw [auxVmapTids_getD_toNat cert vmapOff nVars varIdx.toNat hv1 hvLt]
  rcases hdir with ⟨hd0, hvc, hcc⟩ | ⟨hd1, hvc, hcc⟩
  · refine Or.inl ⟨by rw [hvc]; rfl, hpath.symm ▸ List.mem_map.mpr ⟨d, List.mem_range.mpr hdLt, ?_⟩⟩
    have hneg : -(cstC.toInt) = (pathWs.getD (3 * d + 1) 0#64).toInt := by
      rw [hcc, bv64_neg_toInt_exact (Int.le_of_lt (Int.lt_trans (by decide) hpkLo))
        (Int.lt_trans hpkHi (by decide)), Int.neg_neg]
    rw [hpv, hd0, ← hneg]; rfl
  · refine Or.inr ⟨by rw [hvc]; rfl, hpath.symm ▸ List.mem_map.mpr ⟨d, List.mem_range.mpr hdLt, ?_⟩⟩
    rw [hpv, hd1, ← hcc]; rfl

private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem cpc_match_bb_path_bound_cap_wp (Γ : Env)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAuxRd64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) :
    ∀ xs m Q X, cpcMatchBbPathBoundCapSpec xs m Q X →
      Func.wp Γ cpc_match_bb_path_bound_body xs m Q X := by
  rintro ⟨pathPtr, depthBv, vmapPtr, nVarsBv, hypPtr, ⟨⟩⟩ m Q X
    ⟨certPtr, cert, vmapOff, hypOff, hypBs, h, pathWs, path, F, hcertFit, _hpathFit, hdepLe, h3dLe,
     _hnvPos, hnvLe, hvmapPtr, hvmapEnd, hhypPtr, hhypEnd, hhypSlice, hdec, hpathEq, _hdir01, hm,
     hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun hc => absurd hc (by decide))
  have hmCert : (bytes certPtr cert ⋆ (array (t := i64) pathPtr pathWs ⋆ F)) m := by fperm hm
  have hmPath : (array (t := i64) pathPtr pathWs ⋆ (bytes certPtr cert ⋆ F)) m := by fperm hm
  have h8 : 8 ≤ hypBs.length := decodeOneLfkHyp_ge8 hdec
  dsimp only [Func.wp, cpc_match_bb_path_bound_body]; fsteps_straight
  refine wp_call_aux_rd64_off hAuxRd64 hhypPtr (offN := 0) rfl hcertFit
    (Nat.le_trans (Nat.add_le_add_left h8 hypOff) hhypEnd) hmCert ?_
  rw [Nat.add_zero]; generalize hhhDef : auxRd64 cert hypOff = hhdrBv
  fguard_ok herr0 => hkindB; fguard_ok herr0 => hntB
  have hkind0 : (auxRd64 cert hypOff).toNat % 256 = 0 := by
    have h1 := congrArg BitVec.toNat hkindB
    rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, ← hhhDef] at h1; exact h1
  have hnt2 : (auxRd64 cert hypOff).toNat / 256 = 2 := by
    have h1 := congrArg BitVec.toNat hntB
    change (hhdrBv >>> (8 : Nat)).toNat = 2 at h1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hhhDef] at h1; exact h1
  rcases decodeOneLfkHyp_le2 hhypSlice hdec hkind0 hnt2 with ⟨h40, hhEq⟩
  have hhyp40 : hypOff + 40 ≤ cert.length := Nat.le_trans (Nat.add_le_add_left h40 _) hhypEnd
  have rdH : ∀ (off : Nat) {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]},
      a.val.toNat = off → off + 8 ≤ 40 → wp Γ Q X (k (auxRd64 cert (hypOff + off), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (.var hypPtr, a, ()) k) m :=
    fun off {_ _} ha ho hk => wp_call_aux_rd64_off hAuxRd64 hhypPtr ha hcertFit
      (Nat.add_assoc hypOff off 8 ▸ Nat.le_trans (Nat.add_le_add_left ho _) hhyp40) hmCert hk
  fsteps_straight; refine rdH 8 rfl (by decide) ?_
  fsteps_straight; refine rdH 16 rfl (by decide) ?_
  fsteps_straight; refine rdH 24 rfl (by decide) ?_
  fsteps_straight; refine rdH 32 rfl (by decide) ?_
  generalize hv0Def : auxRd64 cert (hypOff + 8) = v0Bv at hhEq ⊢
  generalize hc0Def : auxRd64 cert (hypOff + 16) = c0Bv at hhEq ⊢
  generalize hv1Def : auxRd64 cert (hypOff + 24) = v1Bv at hhEq ⊢
  generalize hc1Def : auxRd64 cert (hypOff + 32) = c1Bv at hhEq ⊢
  fsteps_straight; refine wp_join_same (ts := [i64, i64, i64])
    (fun x => 1 ≤ x.1.toNat ∧ x.1.toNat < nVarsBv.toNat ∧
      (h = ⟨.le, [⟨x.1.toNat, x.2.1.toInt⟩, ⟨0, x.2.2.1.toInt⟩]⟩ ∨
       h = ⟨.le, [⟨0, x.2.2.1.toInt⟩, ⟨x.1.toNat, x.2.1.toInt⟩]⟩))
    (fun _ x hx => ?_) (fun _ hJv => ?_)
  · rcases x with ⟨varIdx, varC, cstC, ⟨⟩⟩; dsimp only at hx; rcases hx with ⟨hvi1, hviLt, hhCase⟩
    (try dsimp only [Blocks.get])
    have hvi1Le : 1 + varIdx.toNat + 1 ≤ 1 + nVarsBv.toNat :=
      Nat.add_le_add_left (Nat.succ_le_of_lt hviLt) 1
    have hvi64 : varIdx.toNat < 2 ^ 63 := Nat.lt_of_lt_of_le hviLt (Nat.le_trans hnvLe (by decide))
    have hvo : (((1 : Val i64) + varIdx) <<< (2 : Val i64)).toNat = 4 * (1 + varIdx.toNat) := by
      have ha : ((1 : Val i64) + varIdx).toNat = 1 + varIdx.toNat := by
        rw [cpc_bv64_add_small (by decide) hvi64]; rfl
      rw [cpc_bv64_shl2_toNat (by
        rw [ha]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hviLt 1)
          (by decide)) (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnvLe 1))
          (by decide))), ha]
    have hvmFit : vmapOff + 4 * (1 + varIdx.toNat) + 4 ≤ cert.length := by
      rw [Nat.add_assoc, show 4 * (1 + varIdx.toNat) + 4 = 4 * (1 + varIdx.toNat + 1) from
        (Nat.mul_add 4 _ 1).symm]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hvi1Le) vmapOff) hvmapEnd
    fsteps_straight
    refine wp_call_aux_rd32_off hAuxRd32 hvmapPtr hvo hcertFit hvmFit hmCert ?_
    generalize hvtDef : auxRd32 cert (vmapOff + 4 * (1 + varIdx.toNat)) = varTidBv
    fsteps_straight; refine wp_loop_inv_same (ts := [i64])
      (fun y => y.1.toNat ≤ depthBv.toNat) (fun y => depthBv.toNat - y.1.toNat)
      (fun _ hJl => by fsteps_straight; exact hJl (0#64, ()) (Nat.zero_le _))
      (fun _ y hdLe ihL => ?_)
    rcases y with ⟨dBv, ⟨⟩⟩; dsimp only at hdLe
    frecipe bb_guard_t herr0 hdLtB
    have hdLt : dBv.toNat < depthBv.toNat := cpc_bv_ult_true hdLtB
    refine bb_d3_mul8_eqs pathPtr dBv (Nat.lt_of_lt_of_le hdLt hdepLe) fun hp0 hp1 hp2 => ?_
    have h3 : ∀ r ≤ 2, 3 * dBv.toNat + r < pathWs.length := fun _ hr =>
      Nat.lt_of_lt_of_le (bb_3d_lt_len hdLt hr) h3dLe
    fsteps_straight; refine wp_load_arr64_at hmPath (h3 0 (by decide)) hp0 ?_
    fsteps_straight; refine wp_load_arr64_at hmPath (h3 1 (by decide)) hp1 ?_
    fsteps_straight; refine wp_load_arr64_at hmPath (h3 2 (by decide)) hp2 ?_
    fguard_ok herr0 => hpkLoB; fguard_ok herr0 => hpkHiB
    have hpkLo := bv64_gt_neg53 hpkLoB; have hpkHi := bv64_lt_pos53 hpkHiB
    refine wp_join0_same True (fun _ _ => ?_) (fun _ hJnext => ?_)
    · (try dsimp only [Blocks.get]); fsteps_straight
      have hdn : (dBv + 1#64).toNat = dBv.toNat + 1 :=
        cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hdLt) depthBv.isLt)
      exact ihL (dBv + 1#64, ()) (by dsimp only; rw [hdn]; exact bb_sub_lt_succ hdLt)
        (by dsimp only; rw [hdn]; exact Nat.succ_le_of_lt hdLt)
    · frecipe bb_guard_t (hJnext trivial) hpvEqB
      have hpvEq : pathWs.getD (3 * dBv.toNat) 0#64 = varTidBv := of_decide_eq_true hpvEqB
      refine wp_join0_same True (fun _ _ => ?_) (fun _ hJp1 => ?_)
      · (try dsimp only [Blocks.get])
        frecipe bb_guard_t (hJnext trivial) hd1B; frecipe bb_guard_t (hJnext trivial) hvcB
        frecipe bb_guard_t (hJnext trivial) hccB; fsteps_straight
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          bb_path_match_close hvi1 hviLt hdLt hpathEq hhCase (by rw [hpvEq, ← hvtDef]) hpkLo hpkHi
            (Or.inr ⟨of_decide_eq_true hd1B, of_decide_eq_true hvcB, of_decide_eq_true hccB⟩)
      · frecipe bb_guard_t (hJp1 trivial) hd0B; frecipe bb_guard_t (hJp1 trivial) hvcB
        frecipe bb_guard_t (hJp1 trivial) hccB; fsteps_straight
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          bb_path_match_close hvi1 hviLt hdLt hpathEq hhCase (by rw [hpvEq, ← hvtDef]) hpkLo hpkHi
            (Or.inl ⟨of_decide_eq_true hd0B, of_decide_eq_true hvcB, of_decide_eq_true hccB⟩)
  · refine wp_join0_same True (fun _ _ => ?_) (fun _ hJe => ?_)
    · (try dsimp only [Blocks.get])
      frecipe bb_guard_t herr0 hv1GeB; frecipe bb_guard_t herr0 hv1LtB
      frecipe bb_guard_t herr0 hv0EqB; fsteps_straight
      exact hJv _ ⟨cpc_bv_ule_true hv1GeB, cpc_bv_ult_true hv1LtB,
        Or.inr (by rw [hhEq, of_decide_eq_true hv0EqB]; rfl)⟩
    · frecipe bb_guard_t (hJe trivial) hv0GeB; frecipe bb_guard_t (hJe trivial) hv0LtB
      frecipe bb_guard_t (hJe trivial) hv1EqB; fsteps_straight
      exact hJv _ ⟨cpc_bv_ule_true hv0GeB, cpc_bv_ult_true hv0LtB,
        Or.inl (by rw [hhEq, of_decide_eq_true hv1EqB]; rfl)⟩
public theorem cpc_match_bb_path_bound_wp (Γ : Env)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAuxRd64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec) :
    ∀ xs m Q X, cpcMatchBbPathBoundSpec xs m Q X →
      Func.wp Γ cpc_match_bb_path_bound_body xs m Q X := fun xs m Q X
    ⟨certPtr, cert, vmapOff, hypOff, hypBs, h, pathWs, path, F, hc, hp, hd, h3, h0, hle, hvp, hve,
      hhp, hhe, hhs, hdec, hpe, hdir, hm, hQ⟩ =>
  cpc_match_bb_path_bound_cap_wp Γ hAuxRd32 hAuxRd64 xs m Q X
    ⟨certPtr, cert, vmapOff, hypOff, hypBs, h, pathWs, path, F, hc, hp, hd, h3, h0,
     Nat.le_trans hle (by decide), hvp, hve, hhp, hhe, hhs, hdec, hpe, hdir, hm, hQ⟩

/-! ## 4. `cpc_check_bb_leaf_wp` (`12`) -/

private theorem bb_u32_pack_lt (b0 b1 b2 b3 : UInt8) :
    b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt_succ b0.toNat_lt)
    (Nat.mul_le_mul_left 256 (Nat.le_of_lt_succ b1.toNat_lt)))
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ b2.toNat_lt)))
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ b3.toNat_lt))) (by decide)
private theorem auxRd64_len8_eq_littleEndian (bs : List UInt8) (h8 : bs.length = 8) :
    (auxRd64 bs 0).toNat = littleEndian bs := by
  rcases bs with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h8
  unfold auxRd64 auxRd32
  have hlo := bb_u32_pack_lt b0 b1 b2 b3; have hhi := bb_u32_pack_lt b4 b5 b6 b7
  simp only [littleEndian, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  have hmod : ∀ {n : Nat}, n < 2 ^ 32 → (BitVec.ofNat 64 n).toNat = n := fun hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
  rw [cpc_bv64_or_shl32_toNat ((hmod hlo).symm ▸ hlo) ((hmod hhi).symm ▸ hhi), hmod hlo, hmod hhi]
  simp only [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_zero, Nat.add_zero]
private theorem bytes64_getD_auxRd64 :
    ∀ (ws : List (BitVec 64)) (k : Nat), k < ws.length →
      auxRd64 (bytes64 ws) (8 * k) = ws.getD k 0#64
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    have hwLen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytes64 rest) 0 = w
    rw [← auxRd64_take (n := 8) (by decide), List.take_left' hwLen]; apply BitVec.eq_of_toNat_eq
    rw [auxRd64_len8_eq_littleEndian _ hwLen]; have hle := Common.littleEndian_bytes64_eq [w]
    have hb1 : bytes64 [w] = Int.toBytes 8 w.toInt := List.append_nil _
    rw [hb1] at hle; simpa [Common.streamOf] using hle
  | w :: rest, k + 1, hk => by
    have hwLen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytes64 rest) (8 * (k + 1)) = rest.getD k 0#64
    rw [show 8 * (k + 1) = 8 + 8 * k by rw [Nat.mul_succ, Nat.add_comm], ← auxRd64_drop,
      List.drop_left' hwLen]
    exact bytes64_getD_auxRd64 rest k (Nat.lt_of_succ_lt_succ hk)
private theorem bb_leaf_lfk_mem_pack {in0Ptr certPtr workPtr pathPtr leafWork : BitVec 64}
    {in0 cert : List UInt8} {stBs : List UInt8} {factWs : List (BitVec 32)}
    {pathWs : List (BitVec 64)} {factOff auxOff lpOff lpLen lcOff lcLen leafWlen leafRem : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hlcEnd : auxOff + lcOff + lcLen ≤ cert.length)
    (hdisj : lpOff + lpLen ≤ lcOff ∨ lcOff + lcLen ≤ lpOff)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hremFit : leafWork.toNat + leafRem < 2 ^ 64) (hwLe : leafWlen ≤ leafRem)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
      array (t := i64) pathPtr pathWs ⋆ region leafWork leafRem ⋆ F) m) :
    let pb := (cert.drop (auxOff + lpOff)).take lpLen
    let cb := (cert.drop (auxOff + lcOff)).take lcLen
    ∃ (wb : List UInt8) (Flfk : Mem 64 → Prop),
      pb.length = lpLen ∧ cb.length = lcLen ∧ wb.length = leafWlen ∧
      (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
        bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
        bytes leafWork wb ⋆ Flfk) m ∧
      ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff)) pb ⋆
          bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff)) cb ⋆
          bytes leafWork wb' ⋆ Flfk) m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
          array (t := i64) pathPtr pathWs ⋆ region leafWork leafRem ⋆ F) m' := by
  dsimp only
  have hdisj' : auxOff + lpOff + lpLen ≤ auxOff + lcOff ∨ auxOff + lcOff + lcLen ≤ auxOff + lpOff :=
    hdisj.elim (fun h => Or.inl (Nat.add_assoc auxOff _ _ ▸ Nat.add_le_add_left h auxOff))
      (fun h => Or.inr (Nat.add_assoc auxOff _ _ ▸ Nat.add_le_add_left h auxOff))
  rcases cpc_bytes_split_two_disjoint certPtr cert (auxOff + lpOff) lpLen (auxOff + lcOff) lcLen
    hlpEnd hlcEnd hdisj' (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit))
    with ⟨Fc0, hcert2⟩
  have hregSp := region_split_eq (a := leafWork) (n1 := leafWlen) (n2 := leafRem - leafWlen)
    (n := leafRem) (Nat.add_sub_of_le hwLe)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hremFit))
  have hm1 : (region leafWork leafWlen ⋆ (region (leafWork + BitVec.ofNat 64 leafWlen)
      (leafRem - leafWlen) ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
      array (t := i64) pathPtr pathWs ⋆ F)) m := by rw [hregSp] at hm; fperm hm
  obtain ⟨wb, hwbLen, hmWb⟩ := region_sep_elim hm1; change (bytes leafWork wb ⋆ _) m at hmWb
  let Flfk : Mem 64 → Prop :=
    Fc0 ⋆ region (leafWork + BitVec.ofNat 64 leafWlen) (leafRem - leafWlen) ⋆ bytes in0Ptr in0 ⋆
    bytes workPtr stBs ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
    array (t := i64) pathPtr pathWs ⋆ F
  refine ⟨wb, Flfk,
    List.length_take_of_le (by rw [List.length_drop]; exact bb_le_sub_of_add_le hlpEnd),
    List.length_take_of_le (by rw [List.length_drop]; exact bb_le_sub_of_add_le hlcEnd), hwbLen,
    by rw [hcert2] at hmWb; fperm [Flfk] hmWb, fun wb' m' hwb'L hm' => ?_⟩
  have hmM : ((region leafWork leafWlen ⋆
        region (leafWork + BitVec.ofNat 64 leafWlen) (leafRem - leafWlen)) ⋆
      ((bytes (certPtr + BitVec.ofNat 64 (auxOff + lpOff))
          ((cert.drop (auxOff + lpOff)).take lpLen) ⋆
        bytes (certPtr + BitVec.ofNat 64 (auxOff + lcOff))
          ((cert.drop (auxOff + lcOff)).take lcLen) ⋆ Fc0) ⋆
       bytes in0Ptr in0 ⋆ bytes workPtr stBs ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
       array (t := i64) pathPtr pathWs ⋆ F)) m' := by
    sep_frame [Flfk] hm'; exact fun _ hb => (hwb'L.trans hwbLen) ▸ bytes_to_region hb
  rw [← hregSp, ← hcert2] at hmM; fperm hmM
private def bbLeafStart (hs : List (Nat × Nat)) (posW : Nat) : Prop :=
  match hs with | [] => posW = 2 | (p, _) :: _ => p = 2
private def bbLeafHeadEq (hs : List (Nat × Nat)) (off : Nat) : Prop :=
  match hs with | [] => True | (p, _) :: _ => p = off
private theorem decodeKind_of_le2 {k : Nat} (hk : k ≤ 2) :
    ∃ kd, Linarith.decodeKind k = some kd := by
  match k with
  | 0 => exact ⟨.le, rfl⟩
  | 1 => exact ⟨.lt, rfl⟩
  | 2 => exact ⟨.eq, rfl⟩
  | n + 3 => exact absurd hk (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 2 < 3)
      (Nat.le_add_left 3 n)))
private theorem decodeOneLfkHyp_of_slice {cert : List UInt8} {baseOff posW plenW : Nat}
    (hfitCert : baseOff + 8 * plenW ≤ cert.length)
    (hkindLe : (auxRd64 cert (baseOff + 8 * posW)).toNat % 256 ≤ 2)
    (hposFit : posW + 1 + 2 * ((auxRd64 cert (baseOff + 8 * posW)).toNat / 256) ≤ plenW) :
    let nt := (auxRd64 cert (baseOff + 8 * posW)).toNat / 256
    let hypBs := (cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))
    ∃ h : Linarith.LinHyp,
      hypBs.length = 8 * (1 + 2 * nt) ∧ decodeOneLfkHyp? hypBs = some h := by
  dsimp only; generalize hntDef : (auxRd64 cert (baseOff + 8 * posW)).toNat / 256 = nt at hposFit ⊢
  have h8sum : baseOff + 8 * posW + 8 * (1 + 2 * nt) ≤ cert.length := by
    rw [Nat.add_assoc baseOff, ← Nat.mul_add, ← Nat.add_assoc posW 1]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hposFit) baseOff) hfitCert
  have h8le : 8 ≤ 8 * (1 + 2 * nt) :=
    Nat.le_trans (by decide : 8 ≤ 8 * 1) (Nat.mul_le_mul_left 8 (Nat.le_add_right 1 _))
  have hhLen : ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length =
      8 * (1 + 2 * nt) :=
    List.length_take_of_le (by rw [List.length_drop]; exact bb_le_sub_of_add_le h8sum)
  have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))) 0 =
      auxRd64 cert (baseOff + 8 * posW) := by
    rw [auxRd64_take (Nat.zero_add 8 ▸ h8le), auxRd64_drop, Nat.add_zero]
  rcases decodeKind_of_le2 hkindLe with ⟨kd, hkd⟩; refine ⟨⟨kd, (List.range nt).map fun j =>
      { var := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt)))
          (8 * (2 + 2 * j))).toInt }⟩, hhLen, ?_⟩
  unfold decodeOneLfkHyp?
  simp only [show ¬ ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length < 8 by
      rw [hhLen]; exact Nat.not_lt.mpr h8le, ↓reduceIte, hrd0, hkd, hntDef,
    show 8 * (1 + 2 * nt) ≤ ((cert.drop (baseOff + 8 * posW)).take (8 * (1 + 2 * nt))).length by
      rw [hhLen]; exact Nat.le_refl _]
private theorem bb_pws_len8 {pws : List (BitVec 64)} {cert : List UInt8} {baseOff lpLen : Nat}
    (hfit : baseOff + lpLen ≤ cert.length) (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) :
    8 * pws.length = lpLen := by
  have h1 := congrArg List.length hbo
  rw [Common.bytes64_length_eq, List.length_take_of_le
    (by rw [List.length_drop]; exact bb_le_sub_of_add_le hfit)] at h1; exact h1
private theorem bb_mul8_add8_self {a b : Nat} (h : a < b) : 8 * a + 8 ≤ 8 * b := by
  rw [show 8 * a + 8 = 8 * (a + 1) from (Nat.mul_succ 8 a).symm]
  exact Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt h)
private theorem bb_pws_getD_eq {pws : List (BitVec 64)} {cert : List UInt8} {baseOff lpLen w : Nat}
    (hfit : baseOff + lpLen ≤ cert.length) (hbo : bytes64 pws = (cert.drop baseOff).take lpLen)
    (hw : w < pws.length) : pws.getD w 0#64 = auxRd64 cert (baseOff + 8 * w) := by
  rw [← bytes64_getD_auxRd64 pws w hw, hbo,
    auxRd64_take (bb_pws_len8 hfit hbo ▸ bb_mul8_add8_self hw), auxRd64_drop]
private theorem bb_decodeTerms_eq_aux {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) {off : Nat} :
    ∀ (nt j : Nat), off + 1 + 2 * (j + nt) ≤ pws.length →
      Linarith.decodeTerms pws (off + 1 + 2 * j) nt =
        ((List.range nt).map fun i =>
          let hypBs := (cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + nt)))
          { var := (auxRd64 hypBs (8 * (1 + 2 * (j + i)))).toNat
            coeff := (auxRd64 hypBs (8 * (2 + 2 * (j + i)))).toInt })
  | 0, _, _ => rfl
  | nt + 1, j, hle => by
    have h2j1 : 1 + 2 * j + 1 = 2 + 2 * j := Nat.add_right_comm 1 (2 * j) 1
    have h2j2 : 2 + 2 * j + 1 ≤ 1 + 2 * (j + (nt + 1)) := by
      have hm := Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.succ_pos nt) j)
      rw [Nat.mul_succ] at hm; rw [Nat.add_right_comm 2 (2 * j) 1, show 2 + 1 = 1 + 2 from rfl,
        Nat.add_assoc 1 2, Nat.add_comm 2 (2 * j)]; exact Nat.add_le_add_left hm 1
    have h2jLt : 1 + 2 * j < 1 + 2 * (j + (nt + 1)) :=
      Nat.lt_of_lt_of_le (by rw [← h2j1]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)) h2j2
    have h2j1Lt : 2 + 2 * j < 1 + 2 * (j + (nt + 1)) := Nat.lt_of_succ_le h2j2
    have hw1Lt : off + 1 + 2 * j < pws.length :=
      Nat.lt_of_lt_of_le (Nat.add_assoc off 1 _ ▸ Nat.add_lt_add_left h2jLt off)
        (Nat.add_assoc off 1 _ ▸ hle)
    have hw2Lt : off + 1 + 2 * j + 1 < pws.length := by
      rw [show off + 1 + 2 * j + 1 = off + (2 + 2 * j) by
        rw [Nat.add_assoc off 1, Nat.add_assoc off, h2j1]]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2j1Lt off) (Nat.add_assoc off 1 _ ▸ hle)
    unfold Linarith.decodeTerms; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hvar : (pws.getD (off + 1 + 2 * j) 0#64).toNat =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (1 + 2 * (j + 0)))).toNat := by
      simp only [Nat.add_zero]; rw [auxRd64_take (bb_mul8_add8_self h2jLt), auxRd64_drop,
        Nat.add_assoc baseOff, ← Nat.mul_add, ← Nat.add_assoc off 1, bb_pws_getD_eq hfit hbo hw1Lt]
    have hcoef : (pws.getD (off + 1 + 2 * j + 1) 0#64).toInt =
        (auxRd64 ((cert.drop (baseOff + 8 * off)).take (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (2 + 2 * (j + 0)))).toInt := by
      simp only [Nat.add_zero]; rw [auxRd64_take (bb_mul8_add8_self h2j1Lt), auxRd64_drop,
        Nat.add_assoc baseOff, ← Nat.mul_add, show off + (2 + 2 * j) = off + 1 + 2 * j + 1 by
          rw [← h2j1, ← Nat.add_assoc, ← Nat.add_assoc], bb_pws_getD_eq hfit hbo hw2Lt]
    dsimp only; rw [List.cons.injEq]; refine ⟨by simp only [hvar, hcoef], ?_⟩
    have hjnt : j + 1 + nt = j + (nt + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
    have ih := bb_decodeTerms_eq_aux hfit hbo (off := off) nt (j + 1) (hjnt.symm ▸ hle)
    rw [hjnt] at ih; rw [show off + 1 + 2 * j + 2 = off + 1 + 2 * (j + 1) by
      rw [Nat.mul_succ, Nat.add_assoc], ih]
    exact List.map_congr_left fun i _ => by
      dsimp only [Function.comp_apply]
      rw [show j + 1 + i = j + (i + 1) by rw [Nat.add_right_comm, Nat.add_assoc]]
private theorem bb_decodeHyps_of_loop {pws : List (BitVec 64)} {cert : List UInt8}
    {baseOff lpLen : Nat} (hfit : baseOff + lpLen ≤ cert.length)
    (hbo : bytes64 pws = (cert.drop baseOff).take lpLen) (hs : List (Nat × Nat)) :
    ∀ (off : Nat),
      (∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
        p < pws.length ∧ nt < 2 ^ 24 ∧ nt = (pws.getD p 0#64).toNat / 256 ∧
        p + 1 + 2 * nt ≤ pws.length ∧
        ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k) →
      bbLeafHeadEq hs off →
      (∀ idx, idx + 1 < hs.length →
        match hs[idx]?, hs[idx + 1]? with
        | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
        | _, _ => True) →
      let endOff := match hs.getLast? with | none => off | some (p, nt) => p + 1 + 2 * nt
      ∃ (hyps : List Linarith.LinHyp),
        Linarith.decodeHyps pws hs.length off = some (hyps, endOff) ∧ hyps.length = hs.length ∧
        ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
          hs[idx]? = some (p, nt) → hyps[idx]? = some h →
          decodeOneLfkHyp? ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) = some h := by
  have hpwsLen : 8 * pws.length = lpLen := bb_pws_len8 hfit hbo
  induction hs with
  | nil => intro off _ _ _; exact ⟨[], rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    intro off hall hhd hchain; rcases hd with ⟨p, nt⟩; dsimp only [bbLeafHeadEq] at hhd; subst hhd
    obtain ⟨hpLt, hntLt, hntEq, hfitP, hk, hkDec⟩ := hall 0 p nt rfl
    have hntMod : ((pws.getD p 0#64).toNat / 256) % 2 ^ 24 = nt := by
      rw [← hntEq, Nat.mod_eq_of_lt hntLt]
    have htlHd : bbLeafHeadEq tl (p + 1 + 2 * nt) := by
      cases tl with | nil => trivial | cons _ _ => exact hchain 0 (by simp)
    obtain ⟨rest, hdecR, hlenR, hmemR⟩ := ih (p + 1 + 2 * nt)
      (fun idx p' nt' hg => hall (idx + 1) p' nt' hg) htlHd
      (fun idx hi => hchain (idx + 1) (Nat.succ_lt_succ hi))
    have hdec : Linarith.decodeHyps pws (tl.length + 1) p =
        some (⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest,
          match tl.getLast? with
          | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by
      unfold Linarith.decodeHyps; dsimp only
      simp only [hpLt, ↓reduceIte, hkDec, hntMod, hfitP, hdecR]
    have hend : (match ((p, nt) :: tl).getLast? with
        | none => p | some (p', nt') => p' + 1 + 2 * nt') =
        (match tl.getLast? with
        | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by cases tl <;> rfl
    rw [hend]
    refine ⟨⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest, hdec, by simp [hlenR], ?_⟩
    intro idx p' nt' h' hget1 hget2
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget1 hget2
      obtain ⟨rfl, rfl⟩ := hget1; subst hget2
      have h8sum : baseOff + 8 * p + 8 * (1 + 2 * nt) ≤ cert.length := by
        rw [Nat.add_assoc baseOff, ← Nat.mul_add, ← Nat.add_assoc p 1]
        exact Nat.le_trans (Nat.add_le_add_left (hpwsLen ▸ Nat.mul_le_mul_left 8 hfitP) _) hfit
      have h8le : 8 ≤ 8 * (1 + 2 * nt) :=
        Nat.le_trans (by decide : 8 ≤ 8 * 1) (Nat.mul_le_mul_left 8 (Nat.le_add_right 1 _))
      have htkLen : ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length =
          8 * (1 + 2 * nt) :=
        List.length_take_of_le (by rw [List.length_drop]; exact bb_le_sub_of_add_le h8sum)
      have hrd0 : auxRd64 ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))) 0 =
          pws.getD p 0#64 := by
        rw [auxRd64_take (Nat.zero_add 8 ▸ h8le), auxRd64_drop, Nat.add_zero,
          bb_pws_getD_eq hfit hbo hpLt]
      unfold decodeOneLfkHyp?
      simp only [show ¬ ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length < 8 by
          rw [htkLen]; exact Nat.not_lt.mpr h8le, ↓reduceIte, hrd0, hkDec, ← hntEq,
        show 8 * (1 + 2 * nt) ≤ ((cert.drop (baseOff + 8 * p)).take (8 * (1 + 2 * nt))).length by
          rw [htkLen]; exact Nat.le_refl _, Option.some.injEq]; congr 1
      have hdt := bb_decodeTerms_eq_aux hfit hbo (off := p) nt 0
        (by simpa only [Nat.zero_add] using hfitP)
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hdt.symm
    | succ idx' => exact hmemR idx' p' nt' h' hget1 hget2
private theorem bb_hyp_list_snoc {hs : List (Nat × Nat)} {posW nt : Nat}
    (hstart : bbLeafStart hs posW)
    (hend : match hs.getLast? with | none => posW = 2 | some (pl, ntl) => posW = pl + 1 + 2 * ntl)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1 | _, _ => True) :
    bbLeafStart (hs ++ [(posW, nt)]) (posW + 1 + 2 * nt) ∧
    (match (hs ++ [(posW, nt)]).getLast? with
      | none => posW + 1 + 2 * nt = 2 | some (pl, ntl) => posW + 1 + 2 * nt = pl + 1 + 2 * ntl) ∧
    (∀ i, i + 1 < (hs ++ [(posW, nt)]).length →
      match (hs ++ [(posW, nt)])[i]?, (hs ++ [(posW, nt)])[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1 | _, _ => True) := by
  refine ⟨by cases hs <;> exact hstart, by
    rw [List.getLast?_eq_getElem?, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero], ?_⟩
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi; by_cases h1 : i + 1 < hs.length
    · rw [List.getElem?_append_left (Nat.lt_of_succ_lt h1), List.getElem?_append_left h1]
      exact hchain i h1
    · have hiEq : i + 1 = hs.length := bb_eq_of_lt_succ hi h1
      have hiLt : i < hs.length := hiEq ▸ Nat.lt_succ_self i
      have hlast : hs.getLast? = hs[i]? := by
        rw [List.getLast?_eq_getElem?, ← hiEq, Nat.add_sub_cancel]
      rw [hlast, List.getElem?_eq_getElem hiLt] at hend
      rw [List.getElem?_append_left hiLt, List.getElem?_append_right (Nat.le_of_eq hiEq.symm),
        hiEq, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem hiLt]
      rcases hsi : hs[i] with ⟨pl, ntl⟩; rw [hsi] at hend; exact hend
private theorem bb_leaf_close_witness {d : DagView} {premTerms : List TermId} {concl : TermId}
    {cert : List UInt8} {path : List (Nat × Int × Bool)} {pws : List (BitVec 64)}
    {auxOff lpOff lpLen vmapOff nVars : Nat} {hs : List (Nat × Nat)}
    (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length) (hlpGe16 : 16 ≤ lpLen)
    (hbo : bytes64 pws = (cert.drop (auxOff + lpOff)).take lpLen)
    (hwit : Linarith.LfkUnsatWitness pws) (hnvPos : 1 ≤ nVars)
    (hnvHdr : (auxRd64 cert (auxOff + lpOff) >>> 32).toNat = nVars)
    (hnhHdr : hs.length = (auxRd64 cert (auxOff + lpOff + 8) &&& 0xFFFFFFFF#64).toNat)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1),
      vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int)
    (hstart : bbLeafStart hs (lpLen / 8)) (hnhPos : 0 < hs.length)
    (hchain : ∀ i, i + 1 < hs.length →
      match hs[i]?, hs[i + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hall : ∀ (i p nt : Nat), hs[i]? = some (p, nt) →
      p < lpLen / 8 ∧ nt < 2 ^ 24 ∧ nt = (auxRd64 cert (auxOff + lpOff + 8 * p)).toNat / 256 ∧
      (auxRd64 cert (auxOff + lpOff + 8 * p)).toNat % 256 ≤ 2 ∧ p + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, decodeOneLfkHyp? ((cert.drop (auxOff + lpOff + 8 * p)).take (8 * (1 + 2 * nt))) =
          some h ∧
        (DagLinHypJustified d premTerms concl 0
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) h ∨
         bbPathBoundMatchesHyp
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) path h)) :
    RawBbSubtreeOk d premTerms concl path := by
  have hpwsLen8 : 8 * pws.length = lpLen := bb_pws_len8 hlpEnd hbo
  have hpwsDiv : pws.length = lpLen / 8 := by rw [← hpwsLen8, Nat.mul_div_cancel_left _ (by decide)]
  have hpwsGe2 : 2 ≤ pws.length := by
    rw [hpwsDiv]; exact Nat.le_div_iff_mul_le (by decide) |>.mpr hlpGe16
  have hhd2 : bbLeafHeadEq hs 2 := by
    cases hs with | nil => exact absurd hnhPos (Nat.not_lt_zero _) | cons _ _ => exact hstart
  obtain ⟨hyps, hdecH, hlenH, hlink⟩ := bb_decodeHyps_of_loop hlpEnd hbo hs 2
    (fun i p nt hg => by
      obtain ⟨hp, hnt, hntE, hkLe, hfi, _⟩ := hall i p nt hg
      have hpPws : p < pws.length := hpwsDiv.symm ▸ hp
      rw [← bb_pws_getD_eq hlpEnd hbo hpPws] at hntE hkLe
      exact ⟨hpPws, hnt, hntE, hpwsDiv.symm ▸ hfi, decodeKind_of_le2 hkLe⟩)
    hhd2 hchain
  have hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    rw [hnhHdr, bb_pws_getD_eq hlpEnd hbo (Nat.lt_of_lt_of_le (by decide : 1 < 2) hpwsGe2),
      Nat.mul_one, BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
  have hnvEq : (pws.getD 0 0#64 >>> 32).toNat = 1 + vmapTids.length := by
    rw [bb_pws_getD_eq hlpEnd hbo (Nat.lt_of_lt_of_le (by decide : 0 < 2) hpwsGe2),
      Nat.mul_zero, Nat.add_zero, hnvHdr, auxVmapTids_length, Nat.add_comm,
      Nat.sub_add_cancel hnvPos]
  refine RawBbSubtreeOk.leaf path vmapTids pws hyps _ hvmapOk hwit hnvEq
    (by rwa [← hnhEq]) fun h hhMem => ?_
  rcases List.mem_iff_getElem.mp hhMem with ⟨i, hiLt, rfl⟩
  have hiHs : i < hs.length := hlenH ▸ hiLt
  have hhyGet : hyps[i]? = some (hyps[i]'hiLt) := List.getElem?_eq_getElem hiLt
  obtain ⟨⟨p, nt⟩, hhsGet⟩ : ∃ pr, hs[i]? = some pr := ⟨hs[i]'hiHs, List.getElem?_eq_getElem hiHs⟩
  obtain ⟨_, _, _, _, _, h', hh'Dec, hh'Ok⟩ := hall i p nt hhsGet
  have hEq : h' = hyps[i]'hiLt := Option.some.inj (hh'Dec.symm.trans (hlink i p nt _ hhsGet hhyGet))
  rwa [← hEq]
private abbrev BbLeafMem (in0Ptr certPtr workPtr pathPtr leafWork : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff : Nat) (factWs : List (BitVec 32))
    (pathWs : List (BitVec 64)) (leafRem : Nat) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
  array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
  array (t := i64) pathPtr pathWs ⋆ region leafWork leafRem ⋆ F
private theorem sep_leaf_just {P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop} {m : Mem 64} :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ emp ⋆ P6 ⋆ (P5 ⋆ P7)) m ↔
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m :=
  ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem wp_bb_rd_node32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {nodeOff offN : Nat} {R : Mem 64 → Prop}
    (hnodePtr : a0.val = certPtr + BitVec.ofNat 64 nodeOff) (hoff : a1.val.toNat = offN)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64) (hnodeEnd : nodeOff + 24 ≤ cert.length)
    (hoffLe : offN ≤ 16) (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (auxRd32 cert (nodeOff + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m :=
  wp_call_aux_rd32_off hAux hnodePtr hoff hfit
    (Nat.add_assoc nodeOff offN 4 ▸ Nat.le_trans
      (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right hoffLe 4) (by decide)) nodeOff)
      hnodeEnd) hm hk
private theorem wp_bb_rd_lp64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} {auxOff lpOff lpLen offN : Nat}
    {R : Mem 64 → Prop}
    (hlpPtr : a0.val = certPtr + BitVec.ofNat 64 (auxOff + lpOff)) (hoff : a1.val.toNat = offN)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64) (hlpEnd : auxOff + lpOff + lpLen ≤ cert.length)
    (hoffLe : offN + 8 ≤ lpLen) (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (auxRd64 cert (auxOff + lpOff + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd64" (a0, a1, ()) k) m :=
  wp_call_aux_rd64_off hAux hlpPtr hoff hfit
    (Nat.add_assoc (auxOff + lpOff) offN 8 ▸ Nat.le_trans (Nat.add_le_add_left hoffLe _) hlpEnd)
    hm hk
private theorem cpc_bb_leaf_ctx_info {P : Prop} {wfMode : WfMode}
    {in0Ptr in0Len certPtr certLen workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec}
    {premTerms : List TermId}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hk : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes →
      workPtr.toNat + workLen.toNat < 2 ^ 64 →
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
        ws.state.cur_depth →
      RawCertFramed cert → certPtr.toNat + cert.length < 2 ^ 64 →
      c.header = (certHdrAt cert).toWire →
      c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length → P) : P := by
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  rcases hact with ⟨hctx, hworkFit, _, hstEq, _, _, _, _, _, _, _, _, _, _⟩
  have hinv := rawDagCtx_inv hctx
  exact hk hctx hworkFit hstEq hu.1 hu.2.1 hinv.2.2.2.1 hu.2.2.2.2.2.1
private def BbLeafLoopInv (d : DagView) (premTerms : List TermId) (concl : TermId)
    (in0Ptr certPtr workPtr pathPtr leafWork : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff auxOff lpOff lpLen vmapOff nVars nHyps plenW : Nat)
    (factWs : List (BitVec 32)) (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool))
    (leafRem : Nat) (F : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop := fun x ml =>
  let posW := x.1; let hi := x.2.1
  hi.toNat ≤ nHyps ∧ posW.toNat ≤ plenW ∧
  BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert stBs factOff factWs pathWs
    leafRem F ml ∧
  ∃ hs : List (Nat × Nat), hs.length = hi.toNat ∧ bbLeafStart hs posW.toNat ∧
    (match hs.getLast? with
      | none => posW.toNat = 2 | some (pl, ntl) => posW.toNat = pl + 1 + 2 * ntl) ∧
    (∀ idx, idx + 1 < hs.length →
      match hs[idx]?, hs[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1 | _, _ => True) ∧
    (∀ (idx pIdx nt : Nat), hs[idx]? = some (pIdx, nt) →
      pIdx < lpLen / 8 ∧ nt < 2 ^ 24 ∧
      nt = (auxRd64 cert (auxOff + lpOff + 8 * pIdx)).toNat / 256 ∧
      (auxRd64 cert (auxOff + lpOff + 8 * pIdx)).toNat % 256 ≤ 2 ∧
      pIdx + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, decodeOneLfkHyp? ((cert.drop (auxOff + lpOff + 8 * pIdx)).take (8 * (1 + 2 * nt))) =
          some h ∧
        (DagLinHypJustified d premTerms concl 0
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) h ∨
         bbPathBoundMatchesHyp
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) path h))
private def BbLeafHypJust (d : DagView) (premTerms : List TermId) (concl : TermId)
    (in0Ptr certPtr workPtr pathPtr leafWork : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff auxOff vmapOff nVars : Nat)
    (factWs : List (BitVec 32)) (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool))
    (leafRem : Nat) (F : Mem 64 → Prop) (hyp : Linarith.LinHyp) : Mem 64 → Prop := fun mlJ =>
  BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert stBs factOff factWs pathWs
    leafRem F mlJ ∧
  (DagLinHypJustified d premTerms concl 0
    (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) hyp ∨
   bbPathBoundMatchesHyp
    (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) path hyp)

private c0_subexpr_slice! bbLeafSlice from cpc_check_bb_leaf_body at []
  cut [kLeafIter at [after_call "cpc_cert_aux_off", after_call "cpc_aux_rd32",
         after_call "cpc_aux_rd32", after_call "cpc_aux_rd32", after_call "cpc_aux_rd32",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         after_call "cpc_aux_rd64", after_call "cpc_aux_rd64", to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_aux_rd32", to_jnz, jnzF, after_call "cpc_validate_vmap", to_jnz, jnzF,
         to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_loop, body 0, to_jnz, jnzT],
       kLeafFinish at [after_call "cpc_cert_aux_off", after_call "cpc_aux_rd32",
         after_call "cpc_aux_rd32", after_call "cpc_aux_rd32", after_call "cpc_aux_rd32",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         after_call "cpc_aux_rd64", after_call "cpc_aux_rd64", to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_aux_rd32", to_jnz, jnzF, after_call "cpc_validate_vmap", to_jnz, jnzF,
         to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_loop, body 0, to_jnz, jnzF]]
public theorem cpc_check_bb_leaf_wp (Γ : Env)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAuxRd64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hVmap : Γ.Has "cpc_validate_vmap" cpcValidateVmapCapSpec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec)
    (hPath : Γ.Has "cpc_match_bb_path_bound" cpcMatchBbPathBoundCapSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec) :
    ∀ xs m Q X, cpcCheckBbLeafSpec xs m Q X → Func.wp Γ cpc_check_bb_leaf_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, nodePtr, pathPtr, depthBv, leafWork, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
     allNodes, stepIdx, pos, ws, s, premTerms, nodeOff, pathWs, path, leafRem, F, hstepPtr, hact,
     hnodePtr, hnodeEnd, hdepLe, hpwLen, hpathLe, hlwGe, hlwSum, hpathEq, hdir01, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  have herr0 : ∀ m', BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert
      ws.state.toBytes wl.factOff ws.fact pathWs leafRem F m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm; have hactCopy := hact
  refine cpc_bb_leaf_ctx_info hact fun hctx hworkFit hstEq hcf hcertFit hcHdr hauxFit => ?_
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hcertLe64 : cert.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  obtain ⟨Rcert, hmCert⟩ : ∃ R, (bytes certPtr cert ⋆ R) m := by fperm hm
  obtain ⟨Rst, hmSt⟩ : ∃ R, (bytes workPtr ws.state.toBytes ⋆ R) m := by fperm hm
  let ch := certHdrAt cert; have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 hmCert
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWorkLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hauxBytesBvN : (BitVec.setWidth 64 ch.aux_bytes).toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
    rw [bv32_setWidth64_toNat, ← this, ← hcHdr]
  fsplit_wp bbLeafSlice_eq
  refine wp_let_tail2 fun kLeafIter kLeafFinish hkLeafIter hkLeafFinish => ?_
  unfold bbLeafSlice; frecipe bb_st hmSt; rw [hstCert]
  fsteps_straight; c0_hcall hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; rw [← hcHdr]; frecipe bb_ch ch hmCh
  have rdN : ∀ (o : Nat) {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]},
      a.val.toNat = o → o ≤ 16 → wp Γ Q X (k (auxRd32 cert (nodeOff + o), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (.var nodePtr, a, ()) k) m :=
    fun o {_ _} ha ho hk => wp_bb_rd_node32 hAuxRd32 hnodePtr (offN := o) ha hcertFit hnodeEnd ho
      hmCert hk
  fsteps_straight; refine rdN 4 rfl (by decide) ?_
  fsteps_straight; refine rdN 8 rfl (by decide) ?_
  fsteps_straight; refine rdN 12 rfl (by decide) ?_
  fsteps_straight; refine rdN 16 rfl (by decide) ?_
  generalize hlpODef : auxRd32 cert (nodeOff + 4) = lpOffBv
  generalize hlpLDef : auxRd32 cert (nodeOff + 8) = lpLenBv
  generalize hlcODef : auxRd32 cert (nodeOff + 12) = lcOffBv
  generalize hlcLDef : auxRd32 cert (nodeOff + 16) = lcLenBv
  fguard_ok herr0M; fguard_ok herr0M
  fguard_ok herr0M => hlpOLeB; fguard_ok herr0M => hlpLLeB
  fguard_ok herr0M => hlcOLeB; fguard_ok herr0M => hlcLLeB
  fguard_ok herr0M => hlpL8B; fguard_ok herr0M => hlpGe16
  fguard_ok herr0M; fguard_ok herr0M => hlcGe16
  have hlpOLe : lpOffBv.toNat ≤ auxBytes := by rwa [hauxBytesBvN] at hlpOLeB
  have hlpLLe : lpLenBv.toNat ≤ auxBytes - lpOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlpOLeB), hauxBytesBvN] at hlpLLeB
  have hlcOLe : lcOffBv.toNat ≤ auxBytes := by rwa [hauxBytesBvN] at hlcOLeB
  have hlcLLe : lcLenBv.toNat ≤ auxBytes - lcOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlcOLeB), hauxBytesBvN] at hlcLLeB
  have hlpSumAux : lpOffBv.toNat + lpLenBv.toNat ≤ auxBytes := bb_add_le_of_le_sub hlpOLe hlpLLe
  have hlcSumAux : lcOffBv.toNat + lcLenBv.toNat ≤ auxBytes := bb_add_le_of_le_sub hlcOLe hlcLLe
  have hlpMod8 : lpLenBv.toNat % 8 = 0 := bv64_mod8_zero_of_and7 hlpL8B
  have hlpAddN : (lpOffBv + lpLenBv).toNat = lpOffBv.toNat + lpLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlpSumAux (Nat.lt_trans haux32
      (by decide)))]
  have hlcAddN : (lcOffBv + lcLenBv).toNat = lcOffBv.toNat + lcLenBv.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlcSumAux (Nat.lt_trans haux32
      (by decide)))]
  refine wp_join0_same
    (lpOffBv.toNat + lpLenBv.toNat ≤ lcOffBv.toNat ∨ lcOffBv.toNat + lcLenBv.toNat ≤ lpOffBv.toNat)
    (fun _ hdisj => ?_)
    (fun _ hJDisj => by
      fsteps_straight; refine wp_jnz_split' (fun h1B => ?_) (fun _ => ?_)
      · fsteps_straight; apply hJDisj; left
        have h1 : (lpOffBv + lpLenBv).ule lcOffBv = true := h1B
        simp only [BitVec.ule, decide_eq_true_eq, hlpAddN] at h1; exact h1
      · frecipe bb_guard_t herr0M h2B; fsteps_straight; apply hJDisj; right
        have h2 : (lcOffBv + lcLenBv).ule lpOffBv = true := h2B
        simp only [BitVec.ule, decide_eq_true_eq, hlcAddN] at h2; exact h2)
  (try dsimp only [Blocks.get])
  have hptrOf : ∀ x : BitVec 64, certPtr + BitVec.ofNat 64 c.header.layout.auxOff + x =
      certPtr + BitVec.ofNat 64 (auxOff + x.toNat) := fun x => by
    conv => lhs; rw [cpc_bv64_eq_ofNat_toNat x]
    exact ptr_add_ofNat_assoc certPtr auxOff x.toNat
  have hlpPtrEq := hptrOf lpOffBv; have hlcPtrEq := hptrOf lcOffBv
  have hlpEndCert : auxOff + lpOffBv.toNat + lpLenBv.toNat ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸ Nat.le_trans (Nat.add_le_add_left hlpSumAux auxOff) hauxFit
  have hlcEndCert : auxOff + lcOffBv.toNat + lcLenBv.toNat ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸ Nat.le_trans (Nat.add_le_add_left hlcSumAux auxOff) hauxFit
  fsteps_straight; refine wp_bb_rd_lp64 hAuxRd64 hlpPtrEq (offN := 0) rfl hcertFit hlpEndCert
    (Nat.le_trans (by decide) hlpGe16) hmCert ?_
  fsteps_straight; refine wp_bb_rd_lp64 hAuxRd64 hlpPtrEq (offN := 8) rfl hcertFit hlpEndCert
    (Nat.le_trans (by decide) hlpGe16) hmCert ?_
  rw [Nat.add_zero]; generalize hh0Def : auxRd64 cert (auxOff + lpOffBv.toNat) = h0Bv
  generalize hh1Def : auxRd64 cert (auxOff + lpOffBv.toNat + 8) = h1Bv; fguard_ok herr0M
  fguard_ok herr0M => hnvNzB; fguard_ok herr0M => hnvMaxB; fguard_ok herr0M => hnhNzB
  generalize hnvDef : h0Bv >>> (32 : Nat) = nVarsBv at hnvNzB hnvMaxB ⊢
  have hnvMax : nVarsBv.toNat ≤ 0x04000000 := hnvMaxB
  generalize hnhDef : h1Bv &&& 0xFFFFFFFF#64 = nHypsBv at hnhNzB ⊢
  have hnvPos : 1 ≤ nVarsBv.toNat := bb_pos_of_ne0 hnvNzB
  have hnhPos : 1 ≤ nHypsBv.toNat := bb_pos_of_ne0 hnhNzB
  fsteps_straight; refine wp_join_same (ts := [i64]) (fun x => x.1.toNat ≤ auxBytes)
    (fun _ x hendLe => ?_)
    (fun _ hJEnd => by
      refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
      · fsteps_straight; exact hJEnd _ (hlpAddN.symm ▸ hlpSumAux)
      · fsteps_straight; exact hJEnd _ (hlcAddN.symm ▸ hlcSumAux))
  rcases x with ⟨endAb, ⟨⟩⟩; dsimp only at hendLe; (try dsimp only [Blocks.get]); fsteps_straight
  generalize hvoDef : ((endAb + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)) = vmapOffBv
  fguard_ok herr0M => hvmapOLeB; fguard_ok herr0M => hvmapLLeB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by rwa [hauxBytesBvN] at hvmapOLeB
  have hvmapLLe : 4 * (1 + nVarsBv.toNat) ≤ auxBytes - vmapOffBv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hvmapOLeB), hauxBytesBvN] at hvmapLLeB
    have hnv1N : (nVarsBv + 1#64).toNat = 1 + nVarsBv.toNat := by
      rw [cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_succ hnvMax) (by decide)),
        Nat.add_comm]
    have hsh : ((nVarsBv + 1#64) <<< (2 : Nat)).toNat = 4 * (1 + nVarsBv.toNat) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hnv1N, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.add_le_add_left hnvMax 1)) (by decide)),
        Nat.mul_comm]
    change ((nVarsBv + 1#64) <<< (2 : Nat)).toNat ≤ _ at hvmapLLeB; rwa [hsh] at hvmapLLeB
  have hvmapEndCert : auxOff + vmapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸
      Nat.le_trans (Nat.add_le_add_left (bb_add_le_of_le_sub hvmapOLe hvmapLLe) auxOff) hauxFit
  have hvmapPtrEq := hptrOf vmapOffBv
  fsteps_straight
  refine wp_call_aux_rd32_off hAuxRd32 hvmapPtrEq (offN := 0) rfl hcertFit
    (Nat.add_zero _ ▸ Nat.le_trans (Nat.add_le_add_left
      (Nat.le_trans (by decide : 4 ≤ 4 * 1) (Nat.mul_le_mul_left 4 (Nat.le_add_right 1 _))) _)
      hvmapEndCert) hmCert ?_
  fguard_ok herr0M
  obtain ⟨Rvmap, hmVmap⟩ : ∃ R, (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
    bytes workPtr ws.state.toBytes ⋆ R) m := by fperm hm
  fsteps_straight; c0_hcall hVmap; refine ⟨wfMode, in0Ptr, in0Len,
    certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms, allNodes, ws.state,
    vmapOffBv.toNat, Rvmap, hctx, hstEq, by show 1 ≤ nVarsBv.toNat; exact hnvPos,
    Nat.le_trans hnvMax (by decide), by decide, hvmapPtrEq, hvmapEndCert, hmVmap,
    fun rVm hrVm01 hrVmOk => ?_⟩
  fguard_ok herr0M => hrVmNe0
  have hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1),
      vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int := by
    simpa using hrVmOk (hrVm01.resolve_left hrVmNe0)
  frecipe bb_st hmSt; rw [hstWorkLen]
  fguard_ok herr0M; fsteps_straight
  have hlwFit : leafWork.toNat + leafRem < 2 ^ 64 := hlwSum.symm ▸ hworkFit
  have hrawLwLe :
      ((((workPtr + workLen) - leafWork) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤
        leafRem := by
    have hweN : (workPtr + workLen).toNat = workPtr.toNat + workLen.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hworkFit]
    have hsubN : ((workPtr + workLen) - leafWork).toNat = leafRem := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [hweN, ← hlwSum]; exact Nat.le_add_right _ _)), hweN, ← hlwSum,
        Nat.add_sub_cancel_left]
    have hdivLe : (leafRem / 8) * 8 ≤ leafRem := Nat.div_mul_le_self leafRem 8
    change ((((workPtr + workLen) - leafWork) >>> (3 : Nat)) <<< (3 : Nat)).toNat ≤ _
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdivLe
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlwFit))]
    exact hdivLe
  refine wp_join_same (ts := [i64]) (fun x => x.1.toNat ≤ leafRem ∧ x.1.toNat ≤ 0x40000000)
    (fun _ x hx => ?_)
    (fun _ hJLw => by
      refine wp_jnz_split' (fun hgtB => ?_) (fun hleB => ?_)
      · fsteps_straight; apply hJLw
        have hgt := cpc_bv_ult_true hgtB; change 0x40000000 <
          ((((workPtr + workLen) - leafWork) >>> (3 : BitVec 64)) <<< (3 : BitVec 64)).toNat at hgt
        exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hgt hrawLwLe), Nat.le_refl _⟩
      · fsteps_straight; exact hJLw _ ⟨hrawLwLe, cpc_bv_ult_false hleB⟩)
  rcases x with ⟨lwBv, ⟨⟩⟩; dsimp only at hx; rcases hx with ⟨hlwLeRem, hlwCap⟩
  (try dsimp only [Blocks.get]); fguard_ok herr0M => hlwMinB
  have hscrGe : 8 * nVarsBv.toNat + 64 ≤ leafRem := by
    have h8nv : (nVarsBv <<< (3 : Nat)).toNat = 8 * nVarsBv.toNat :=
      cpc_bv64_shl3_nat_toNat (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnvMax) (by decide))
    have hsh : ((nVarsBv <<< (3 : Nat)) + 64#64).toNat = 8 * nVarsBv.toNat + 64 := by
      have hlt63 : (nVarsBv <<< (3 : Nat)).toNat < 2 ^ 63 := by
        rw [h8nv]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnvMax) (by decide)
      rw [cpc_bv64_add_small hlt63 (by decide), h8nv]; rfl
    change ((nVarsBv <<< (3 : Nat)) + 64#64).toNat ≤ _ at hlwMinB
    rw [hsh] at hlwMinB; exact Nat.le_trans hlwMinB hlwLeRem
  fsteps_straight; let plenWBv := lpLenBv >>> (3 : Nat)
  have hplenWN : plenWBv.toNat = lpLenBv.toNat / 8 := by
    dsimp only [plenWBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlpMul8 : 8 * (lpLenBv.toNat / 8) = lpLenBv.toNat := by
    have h := Nat.div_add_mod lpLenBv.toNat 8; rw [hlpMod8, Nat.add_zero] at h; exact h
  have hlpDivGe2 : 2 ≤ lpLenBv.toNat / 8 := Nat.le_div_iff_mul_le (by decide) |>.mpr hlpGe16
  have hnv32 : nVarsBv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hnvMax (by decide)
  have hnvLo : (nVarsBv &&& 0xFFFFFFFF#64).toNat = nVarsBv.toNat := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hnv32]
  have hnvHi : ((nVarsBv >>> 32) &&& 1#64).toNat = 0 := by
    rw [BitVec.eq_of_toNat_eq (x := nVarsBv >>> 32) (y := 0#64) (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hnv32]; rfl)]; rfl
  have hnvFm : ((nVarsBv >>> 33) &&& 1#64) = 0#64 := by
    rw [BitVec.eq_of_toNat_eq (x := nVarsBv >>> 33) (y := 0#64) (by rw [BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans hnv32 (by decide))]; rfl)]; rfl
  have hpathFit : pathPtr.toNat + 8 * pathWs.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (hpwLen.symm ▸ hpathLe) (Nat.le_add_right _ leafRem)) hlwFit
  refine wp_loop_inv (ts := [i64, i64])
    (BbLeafLoopInv d premTerms s.header.concl in0Ptr certPtr workPtr pathPtr leafWork in0 cert
      ws.state.toBytes wl.factOff auxOff lpOffBv.toNat lpLenBv.toNat vmapOffBv.toNat nVarsBv.toNat
      nHypsBv.toNat plenWBv.toNat ws.fact pathWs path leafRem F)
    (fun x _ => nHypsBv.toNat - x.2.1.toNat)
    (fun _ hJh => by
      fsteps_straight
      exact hJh (2#64, 0#64, ()) m ⟨Nat.zero_le _, hplenWN.symm ▸ hlpDivGe2, hm,
        [], rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => by cases h⟩)
    (fun _ x ml hx ihH => ?_)
  rcases x with ⟨posW, hi, ⟨⟩⟩; dsimp only [BbLeafLoopInv] at hx
  rcases hx with ⟨hhiLe, hposLe, hmL, hs, hhsLen, hhsStart, hhsEnd, hhsChain, hhsAll⟩
  (try dsimp only [Blocks.get]); fsteps_straight
  refine wp_jnz_split' (fun hhiLtB => ?_) (fun hhiGeB => ?_)
  · rw [← hkLeafIter]; have hhiLt : hi.toNat < nHypsBv.toNat := cpc_bv_ult_true hhiLtB
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL; fguard_ok herr0L => hposLtB
    have hposLt : posW.toNat < lpLenBv.toNat / 8 := by
      change posW.toNat < plenWBv.toNat at hposLtB; rwa [hplenWN] at hposLtB
    obtain ⟨RcertL, hmCertL⟩ : ∃ R, (bytes certPtr cert ⋆ R) ml := by fperm hmL
    have hpos8Le : 8 * posW.toNat + 8 ≤ lpLenBv.toNat := hlpMul8 ▸ bb_mul8_add8_self hposLt
    have hpos8Lt64 : 8 * posW.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) hpos8Le) lpLenBv.isLt
    have hp8 : (posW <<< (3 : BitVec 64)).toNat = 8 * posW.toNat :=
      cpc_bv64_shl3_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 8) hpos8Le)
        (Nat.lt_of_le_of_lt (Nat.le_trans hlpLLe (Nat.sub_le _ _))
          (Nat.lt_trans haux32 (by decide))))
    fsteps_straight
    refine wp_bb_rd_lp64 hAuxRd64 hlpPtrEq hp8 hcertFit hlpEndCert hpos8Le hmCertL ?_
    generalize hhhDef : auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat) = hhdrBv
    fguard_ok herr0L => hkindB; fguard_ok herr0L => hnt24B
    fguard_ok herr0L; fguard_ok herr0L => hfitPlenB
    generalize hntDef : hhdrBv >>> (8 : Nat) = ntBv at hnt24B hfitPlenB ⊢
    have hntLt24 : ntBv.toNat < 0x1000000 := hnt24B
    have hntEq : ntBv.toNat =
        (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat / 256 := by
      rw [← hntDef, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhhDef]
    have hkindLe : (auxRd64 cert (auxOff + lpOffBv.toNat + 8 * posW.toNat)).toNat % 256 ≤ 2 := by
      rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, ← hhhDef] at hkindB; exact hkindB
    have hpos32 : posW.toNat < 2 ^ 32 :=
      Nat.lt_trans hposLt (Nat.lt_of_le_of_lt (Nat.div_le_self _ 8)
        (Nat.lt_of_le_of_lt (Nat.le_trans hlpLLe (Nat.sub_le _ _)) haux32))
    have hposNext : ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat =
        posW.toNat + 1 + 2 * ntBv.toNat := by
      have hp1 : (posW + 1#64).toNat = posW.toNat + 1 :=
        cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ hpos32) (by decide))
      have h2ntLt63 : 2 * ntBv.toNat < 2 ^ 63 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hntLt24 (by decide)) (by decide)
      have h2nt : (ntBv <<< (1 : Nat)).toNat = 2 * ntBv.toNat :=
        cpc_bv64_shl1_toNat (Nat.lt_trans h2ntLt63 (by decide))
      rw [cpc_bv64_add_small
        (by rw [hp1]; exact Nat.lt_trans (Nat.succ_lt_succ hpos32) (by decide))
        (by rw [h2nt]; exact h2ntLt63), hp1, h2nt]
    have hfitPlen : posW.toNat + 1 + 2 * ntBv.toNat ≤ lpLenBv.toNat / 8 := by
      change ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat at hfitPlenB
      rwa [hposNext, hplenWN] at hfitPlenB
    rcases decodeOneLfkHyp_of_slice (cert := cert) (baseOff := auxOff + lpOffBv.toNat)
      (posW := posW.toNat) (plenW := lpLenBv.toNat / 8) (hlpMul8.symm ▸ hlpEndCert) hkindLe
      (by rw [← hntEq]; exact hfitPlen) with ⟨hyp, hhypLen, hhypDec⟩
    rw [← hntEq] at hhypLen hhypDec
    have hhypEndCert : auxOff + (lpOffBv.toNat + 8 * posW.toNat) + 8 * (1 + 2 * ntBv.toNat) ≤
        cert.length := by
      rw [← Nat.add_assoc auxOff, Nat.add_assoc (auxOff + lpOffBv.toNat), ← Nat.mul_add,
        ← Nat.add_assoc posW.toNat 1]
      exact Nat.le_trans (Nat.add_le_add_left (hlpMul8 ▸ Nat.mul_le_mul_left 8 hfitPlen) _)
        hlpEndCert
    have hhypPtrEq : (certPtr + BitVec.ofNat 64 c.header.layout.auxOff + lpOffBv) +
        (posW <<< (3 : BitVec 64)) =
        certPtr + BitVec.ofNat 64 (auxOff + (lpOffBv.toNat + 8 * posW.toNat)) := by
      rw [hlpPtrEq, show (posW <<< (3 : BitVec 64)) = BitVec.ofNat 64 (8 * posW.toNat) from
        BitVec.eq_of_toNat_eq (by rw [hp8, bv64_ofNat_toNat_of_lt hpos8Lt64]),
        ptr_add_ofNat_assoc, Nat.add_assoc]
    fsteps_straight; refine wp_join_same (ts := [i64])
      (fun y => (y.1 = 0#64 ∨ y.1 = 1#64) ∧
        (y.1 = 1#64 → bbPathBoundMatchesHyp
          (auxVmapTids (cert.drop (auxOff + vmapOffBv.toNat)) 1 (nVarsBv.toNat - 1)) path hyp))
      (fun _ y hy => ?_)
      (fun _ hJhyp => by
        refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
        · fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
          · obtain ⟨Rpath, hmPath⟩ : ∃ R, (bytes certPtr cert ⋆ array (t := i64) pathPtr pathWs ⋆
              R) ml := by fperm hmL
            fsteps_straight; c0_hcall hPath; refine ⟨certPtr, cert,
              auxOff + vmapOffBv.toNat, auxOff + (lpOffBv.toNat + 8 * posW.toNat),
              (cert.drop (auxOff + lpOffBv.toNat + 8 * posW.toNat)).take (8 * (1 + 2 * ntBv.toNat)),
              hyp, pathWs, path, Rpath, hcertFit, hpathFit, hdepLe,
              by rw [hpwLen]; exact Nat.mul_le_mul_left 3 hdepLe, hnvPos, hnvMax, hvmapPtrEq,
              hvmapEndCert, hhypPtrEq, hhypLen.symm ▸ hhypEndCert,
              by rw [hhypLen, ← Nat.add_assoc], hhypDec, hpathEq, hdir01, hmPath,
              fun rP hrP01 hrPOk => ?_⟩
            fsteps_straight; exact hJhyp (rP, ()) ⟨hrP01, hrPOk⟩
          · fsteps_straight; exact hJhyp (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
        · fsteps_straight; exact hJhyp (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
    rcases y with ⟨hypOk, ⟨⟩⟩; dsimp only at hy; rcases hy with ⟨hhyp01, hhypMatch⟩
    (try dsimp only [Blocks.get]); fsteps_straight
    refine wp_join0
      (BbLeafHypJust d premTerms s.header.concl in0Ptr certPtr workPtr pathPtr leafWork in0 cert
        ws.state.toBytes wl.factOff auxOff vmapOffBv.toNat nVarsBv.toNat ws.fact pathWs path
        leafRem F hyp)
      (fun _ mlJ hJ => ?_) (fun _ hJk => ?_)
    · rcases hJ with ⟨hmJ, hhypOk⟩; (try dsimp only [Blocks.get]); fsteps_straight
      have hhi1 : (hi + (1 : BitVec 64)).toNat = hi.toNat + 1 :=
        cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hhiLt) nHypsBv.isLt)
      obtain ⟨hs1, hs2, hs3⟩ := bb_hyp_list_snoc (nt := ntBv.toNat) hhsStart hhsEnd hhsChain
      refine ihH _ mlJ (by dsimp only; rw [hhi1]; exact bb_sub_lt_succ hhiLt)
        ⟨hhi1.symm ▸ Nat.succ_le_of_lt hhiLt,
         by show ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat ≤ plenWBv.toNat
            rw [hposNext, hplenWN]; exact hfitPlen, hmJ,
         hs ++ [(posW.toNat, ntBv.toNat)], by rw [List.length_append, hhsLen, hhi1]; rfl,
         by show bbLeafStart _ ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat
            rw [hposNext]; exact hs1,
         by show (match (hs ++ [(posW.toNat, ntBv.toNat)]).getLast? with
              | none => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = 2
              | some (pl, ntl) => ((posW + 1#64) + (ntBv <<< (1 : Nat))).toNat = pl + 1 + 2 * ntl)
            rw [hposNext]; exact hs2,
         hs3, fun i p' nt' hget => ?_⟩
      by_cases hilt : i < hs.length
      · rw [List.getElem?_append_left hilt] at hget; exact hhsAll i p' nt' hget
      · have hiEq : i = hs.length := by
          cases Nat.lt_or_ge i (hs ++ [(posW.toNat, ntBv.toNat)]).length with
          | inl hlt2 => rw [List.length_append, List.length_singleton] at hlt2
                        exact bb_eq_of_lt_succ hlt2 hilt
          | inr hge2 => rw [List.getElem?_eq_none hge2] at hget; cases hget
        rw [List.getElem?_append_right (Nat.le_of_eq hiEq.symm), hiEq, Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        exact ⟨hposLt, hntLt24, hntEq, hkindLe, hfitPlen, hyp, hhypDec, hhypOk⟩
    · fsteps_straight; refine wp_jnz_split' (fun _ => ?_) (fun hhoNeB => ?_)
      · fsteps_straight; c0_hcall hJust
        unfold cpcJustifyLfkHypSpec; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hnvFm)]
        refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, vmapOffBv.toNat,
          (cert.drop (auxOff + lpOffBv.toNat + 8 * posW.toNat)).take (8 * (1 + 2 * ntBv.toNat)),
          hyp, leafRem, emp, array (t := i64) pathPtr pathWs ⋆ F, hstepPtr, hactCopy,
          hnvLo.symm ▸ hnvPos, hnvLo.symm ▸ Nat.le_trans hnvMax (by decide),
          by rw [hnvHi]; decide, hvmapPtrEq, hnvLo.symm ▸ hvmapEndCert, hhypDec,
          hnvLo.symm ▸ hscrGe, hlwGe, hlwSum,
          Or.inr ⟨lpOffBv.toNat + 8 * posW.toNat, rfl, hhypPtrEq, hhypLen.symm ▸ hhypEndCert,
            by rw [hhypLen, ← Nat.add_assoc]⟩, sep_leaf_just.mpr hmL,
          fun rJ mlJ hrJ01 hmJ' hrJOk => ?_⟩
        have hmJ : BbLeafMem in0Ptr certPtr workPtr pathPtr leafWork in0 cert
            ws.state.toBytes wl.factOff ws.fact pathWs leafRem F mlJ := sep_leaf_just.mp hmJ'
        fguard_ok (herr0 mlJ hmJ) => hrJNe0; fsteps_straight
        have hj := hrJOk (hrJ01.resolve_left hrJNe0); dsimp only at hj; rw [hnvLo, hnvHi] at hj
        exact hJk mlJ ⟨hmJ, Or.inl hj⟩
      · fsteps_straight
        exact hJk ml ⟨hmL, Or.inr (hhypMatch (hhyp01.resolve_left (of_decide_eq_false hhoNeB)))⟩
  · rw [← hkLeafFinish]
    have hhiEq : hi.toNat = nHypsBv.toNat := Nat.le_antisymm hhiLe (cpc_bv_ult_false hhiGeB)
    have herr0L : Q (0#64, ()) ml := herr0 ml hmL; fguard_ok herr0L => hposEqB
    have hposEq : posW.toNat = lpLenBv.toNat / 8 := by rw [hposEqB, hplenWN]
    rcases bb_leaf_lfk_mem_pack (auxOff := auxOff) (lpOff := lpOffBv.toNat)
      (lpLen := lpLenBv.toNat) (lcOff := lcOffBv.toNat) (lcLen := lcLenBv.toNat)
      (leafWlen := lwBv.toNat) hlpEndCert hlcEndCert hdisj hcertFit hlwFit hlwLeRem hmL
      with ⟨wb, Flfk, hpbL, hcbL, hwbL, hmLfk, hUnfLfk⟩
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]
    rw [hlpPtrEq, hlcPtrEq]; apply hLfk
    refine ⟨_, _, wb, Flfk, hmLfk, hpbL.symm, hcbL.symm, hwbL.symm,
      hpbL.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hlpLLe (Nat.sub_le _ _))
        (Nat.lt_trans haux32 (by decide)),
      hcbL.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hlcLLe (Nat.sub_le _ _))
        (Nat.lt_trans haux32 (by decide)),
      hwbL.symm ▸ Nat.lt_of_le_of_lt hlwCap (by decide),
      fun lr wb' mlF hwb'L hmF hlrOk => ?_⟩
    have hmF' := hUnfLfk wb' mlF hwb'L hmF; fsteps_straight; refine wp_join_same (ts := [i64])
      (fun z => (z.1 = 0#64 ∨ z.1 = 1#64) ∧ (z.1 = 1#64 → lr = 1#64))
      (fun _ z hz => by
        rcases z with ⟨retV, ⟨⟩⟩; dsimp only at hz; rcases hz with ⟨hr01, hrImp⟩
        (try dsimp only [Blocks.get]); fsteps_straight
        refine hQ retV mlF hr01 hmF' fun hr1 => ?_; rcases hlrOk (hrImp hr1) with ⟨pws, hbo, hwit⟩
        have hnvHdrEq : (auxRd64 cert (auxOff + lpOffBv.toNat) >>> 32).toNat = nVarsBv.toNat :=
          congrArg BitVec.toNat (by rw [hh0Def, hnvDef])
        exact bb_leaf_close_witness hlpEndCert hlpGe16 hbo hwit hnvPos hnvHdrEq
          (by rw [hhsLen, hhiEq, hh1Def, hnhDef]) hvmapOk (by rwa [← hposEq])
          (by rw [hhsLen, hhiEq]; exact hnhPos) hhsChain hhsAll)
      (fun _ hJRet => by
        refine wp_jnz_split' (fun hlr1B => ?_) (fun _ => ?_)
        · fsteps_straight; exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => of_decide_eq_true hlr1B⟩
        · fsteps_straight; exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
/-! ## 5. `cpc_check_sub_lia_bb_wp` (`13`) -/
private def bbPath (pathWs : List (BitVec 64)) (d : Nat) : List (Nat × Int × Bool) :=
  (List.range d).map fun i => ((pathWs.getD (3 * i) 0#64).toNat,
    (pathWs.getD (3 * i + 1) 0#64).toInt, (pathWs.getD (3 * i + 2) 0#64) != 0#64)
private theorem bbPath_zero (pathWs : List (BitVec 64)) : bbPath pathWs 0 = [] := rfl
private theorem bbPath_succ (pathWs : List (BitVec 64)) (d : Nat) :
    bbPath pathWs (d + 1) =
      bbPath pathWs d ++
        [((pathWs.getD (3 * d) 0#64).toNat,
          (pathWs.getD (3 * d + 1) 0#64).toInt,
          (pathWs.getD (3 * d + 2) 0#64) != 0#64)] := by
  unfold bbPath; rw [List.range_succ, List.map_append, List.map_singleton]
private theorem bbPath_congr {p1 p2 : List (BitVec 64)} {d : Nat}
    (h : ∀ k < d,
      p1.getD (3 * k) 0#64 = p2.getD (3 * k) 0#64 ∧
      p1.getD (3 * k + 1) 0#64 = p2.getD (3 * k + 1) 0#64 ∧
      p1.getD (3 * k + 2) 0#64 = p2.getD (3 * k + 2) 0#64) :
    bbPath p1 d = bbPath p2 d := by
  unfold bbPath; apply List.map_congr_left; intro k hk
  rcases h k (List.mem_range.mp hk) with ⟨h0, h1, h2⟩; rw [h0, h1, h2]
private def bbNodeVarTid (cert : List UInt8) (treeBase idx : Nat) : Nat :=
  (auxRd32 cert (treeBase + 24 * idx + 4)).toNat
private def bbNodeKval (in0 cert : List UInt8) (p : Prob) (c : Cert)
    (treeBase idx : Nat) : Int :=
  let flit := (auxRd32 cert (treeBase + 24 * idx + 8)).toNat
  let sgn := auxRd32 cert (treeBase + 24 * idx + 12)
  let mag :=
    if flit < p.header.nLit.toNat then
      u64AtByteOff in0 p.header.layout.litOff flit
    else
      u64AtByteOff cert c.header.layout.litXOff (flit - p.header.nLit.toNat)
  if sgn = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
private def BbSynDfsInv (d : DagView) (in0 cert : List UInt8)
    (treeBase nNodes rootIdx : Nat) (premTerms : List TermId) (concl : TermId)
    (dfsIdx dfsSt pathWs : List (BitVec 64)) (sp depth : Nat) : Prop :=
  sp ≤ 32 ∧ depth ≤ 32 ∧
  (∀ k < depth, pathWs.getD (3 * k + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * k + 2) 0#64 = 1#64) ∧
  (sp = 0 → depth = 0 ∧ RawBbSubtreeOk d premTerms concl []) ∧
  (0 < sp →
    (dfsIdx.getD 0 0#64).toNat = rootIdx ∧
    (∀ j < sp, (dfsIdx.getD j 0#64).toNat < nNodes ∧ (dfsSt.getD j 0#64).toNat ≤ 2) ∧
    (∀ j, j + 1 < sp →
      let idx := (dfsIdx.getD j 0#64).toNat; let vt := bbNodeVarTid cert treeBase idx
      let kv := bbNodeKval in0 cert d.prob d.cert treeBase idx
      auxRd32 cert (treeBase + 24 * idx) ≠ 0#64 ∧ vt < d.nNodes ∧ d.nodeSortExt vt = .int ∧
      (((dfsSt.getD j 0#64).toNat = 1 ∧
        (pathWs.getD (3 * j) 0#64).toNat = vt ∧
        (pathWs.getD (3 * j + 1) 0#64).toInt = kv ∧ pathWs.getD (3 * j + 2) 0#64 = 0#64) ∨
       ((dfsSt.getD j 0#64).toNat = 2 ∧
        (pathWs.getD (3 * j) 0#64).toNat = vt ∧
        (pathWs.getD (3 * j + 1) 0#64).toInt = kv + 1 ∧ pathWs.getD (3 * j + 2) 0#64 = 1#64 ∧
        RawBbSubtreeOk d premTerms concl (bbPath pathWs j ++ [(vt, kv, false)])))) ∧
    (let topIdx := (dfsIdx.getD (sp - 1) 0#64).toNat
     let topVt := bbNodeVarTid cert treeBase topIdx
     let topKv := bbNodeKval in0 cert d.prob d.cert treeBase topIdx
     ((dfsSt.getD (sp - 1) 0#64).toNat = 0 ∧ depth = sp - 1) ∨
     ((dfsSt.getD (sp - 1) 0#64).toNat = 1 ∧ depth = sp ∧
       auxRd32 cert (treeBase + 24 * topIdx) ≠ 0#64 ∧
       RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1) ++ [(topVt, topKv, false)])) ∨
     ((dfsSt.getD (sp - 1) 0#64).toNat = 2 ∧ depth = sp ∧
       auxRd32 cert (treeBase + 24 * topIdx) ≠ 0#64 ∧
       RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1)))))
private theorem bb_pw_set3_same {pw : List (BitVec 64)} {d k : Nat} {v0 v1 v2 : BitVec 64}
    (hk : k < d) :
    let pw' := ((pw.set (3 * d) v0).set (3 * d + 1) v1).set (3 * d + 2) v2
    pw'.getD (3 * k) 0#64 = pw.getD (3 * k) 0#64 ∧
    pw'.getD (3 * k + 1) 0#64 = pw.getD (3 * k + 1) 0#64 ∧
    pw'.getD (3 * k + 2) 0#64 = pw.getD (3 * k + 2) 0#64 := by
  dsimp only
  have h0 := bb_3d_ne hk (r := 0) (by decide); simp only [Nat.add_zero] at h0
  have h1 := bb_3d_ne hk (r := 1) (by decide); have h2 := bb_3d_ne hk (r := 2) (by decide)
  exact ⟨by rw [cpc_getD_set_ne h0.2.2, cpc_getD_set_ne h0.2.1, cpc_getD_set_ne h0.1],
    by rw [cpc_getD_set_ne h1.2.2, cpc_getD_set_ne h1.2.1, cpc_getD_set_ne h1.1],
    by rw [cpc_getD_set_ne h2.2.2, cpc_getD_set_ne h2.2.1, cpc_getD_set_ne h2.1]⟩
private theorem bb_pw_set3_at {pw : List (BitVec 64)} {d : Nat} {v0 v1 v2 : BitVec 64}
    (hpw : pw.length = 96) (hd : d < 32) :
    let pw' := ((pw.set (3 * d) v0).set (3 * d + 1) v1).set (3 * d + 2) v2
    pw'.getD (3 * d) 0#64 = v0 ∧ pw'.getD (3 * d + 1) 0#64 = v1 ∧
      pw'.getD (3 * d + 2) 0#64 = v2 := by
  dsimp only; refine ⟨?_, ?_, cpc_getD_set_eq (by
    rw [List.length_set, List.length_set, hpw]; exact bb_3d_lt hd (r := 2) (by decide))⟩
  · rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))),
      cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact cpc_getD_set_eq (hpw.symm ▸ bb_3d_lt hd (r := 0) (by decide))
  · rw [cpc_getD_set_ne (Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact cpc_getD_set_eq (by rw [List.length_set, hpw]; exact bb_3d_lt hd (r := 1) (by decide))
private theorem bbSynDfsInv_init {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)}
    (hrootLt : rootIdx < nNodes) (h0i : (dfsIdx.getD 0 0#64).toNat = rootIdx)
    (h0s : (dfsSt.getD 0 0#64).toNat = 0) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl dfsIdx dfsSt pathWs 1 0 := by
  refine ⟨by decide, by decide, fun _ hk => absurd hk (Nat.not_lt_zero _),
    fun h => absurd h (by decide), fun _ => ⟨h0i, ?_, fun _ hj => absurd (Nat.lt_of_succ_lt_succ hj)
      (Nat.not_lt_zero _), Or.inl ⟨h0s, rfl⟩⟩⟩
  intro j hj; have h0 := Nat.lt_one_iff.mp hj; subst h0
  exact ⟨h0i.symm ▸ hrootLt, h0s.symm ▸ (by decide)⟩
private theorem bbSynDfsInv_pop {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hdepGe : sp - 1 ≤ depth)
    (htopOk : RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1))) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs (sp - 1) (sp - 1) := by
  obtain ⟨hspLe, _, hdir01, _, hpos⟩ := hinv; obtain ⟨hroot0, hbounds, hchain, _⟩ := hpos hspPos
  have hsp1Le : sp - 1 ≤ 32 := Nat.le_trans (Nat.sub_le sp 1) hspLe
  refine ⟨hsp1Le, hsp1Le, fun k hk => hdir01 k (Nat.lt_of_lt_of_le hk hdepGe), ?_, ?_⟩
  · intro hsp0
    have hsp1 : sp = 1 := Nat.le_antisymm (Nat.le_of_sub_eq_zero hsp0) hspPos
    subst hsp1; exact ⟨rfl, by simpa only [Nat.sub_self, bbPath_zero] using htopOk⟩
  · intro hsp'Pos
    have hspGe2 : 2 ≤ sp := by
      have := Nat.add_le_add_right hsp'Pos 1; rwa [Nat.sub_add_cancel hspPos] at this
    refine ⟨hroot0, fun j hj => hbounds j (Nat.lt_of_lt_of_le hj (Nat.sub_le sp 1)),
      fun j hj => hchain j (Nat.lt_of_lt_of_le hj (Nat.sub_le sp 1)), ?_⟩
    have hsp2 : sp - 1 - 1 = sp - 2 := Nat.sub_sub sp 1 1
    have hsp2Lt : sp - 2 + 1 < sp := by
      have h1 : sp - 2 + 1 + 1 = sp := by rw [Nat.add_assoc, Nat.sub_add_cancel hspGe2]
      exact h1 ▸ Nat.lt_succ_self (sp - 2 + 1)
    obtain ⟨htagNe, hvtLt, hvtInt, hstCase⟩ := hchain (sp - 2) hsp2Lt
    dsimp only; rw [hsp2]
    have hsp1Eq : sp - 1 = (sp - 2) + 1 := by
      have h1 : (sp - 2) + 1 + 1 = sp := by rw [Nat.add_assoc, Nat.sub_add_cancel hspGe2]
      exact (Nat.eq_sub_of_add_eq h1).symm
    have hpathStep : bbPath pathWs (sp - 1) = bbPath pathWs (sp - 2) ++
        [((pathWs.getD (3 * (sp - 2)) 0#64).toNat, (pathWs.getD (3 * (sp - 2) + 1) 0#64).toInt,
          (pathWs.getD (3 * (sp - 2) + 2) 0#64) != 0#64)] := by rw [hsp1Eq, bbPath_succ]
    rcases hstCase with ⟨hs1, hp0, hp1, hp2⟩ | ⟨hs2, hp0, hp1, hp2, hLeft⟩
    · right; left; rw [hpathStep, hp0, hp1, hp2] at htopOk; exact ⟨hs1, rfl, htagNe, htopOk⟩
    · right; right; rw [hpathStep, hp0, hp1, hp2] at htopOk
      exact ⟨hs2, rfl, htagNe, RawBbSubtreeOk.split _ _ _ hvtLt hvtInt hLeft htopOk⟩
private theorem bbSynDfsInv_push_common {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp dIdx dep' : Nat}
    {stNew childBv v0 v1 v2 : BitVec 64}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp (if stNew = 1#64 then dIdx else dIdx + 1))
    (hspPos : 0 < sp) (hspLt : sp < 32) (hdIdxEq : dIdx = sp - 1) (hdep' : dep' = sp)
    (hdiL : dfsIdx.length = 32) (hdsL : dfsSt.length = 32) (hpwL : pathWs.length = 96)
    (hstLe2 : stNew.toNat ≤ 2) (hchildLt : childBv.toNat < nNodes)
    (hv2 : v2 = 0#64 ∨ v2 = 1#64)
    (htopNew : let idx := (dfsIdx.getD (sp - 1) 0#64).toNat
      let vt := bbNodeVarTid cert treeBase idx
      let kv := bbNodeKval in0 cert d.prob d.cert treeBase idx
      auxRd32 cert (treeBase + 24 * idx) ≠ 0#64 ∧ vt < d.nNodes ∧ d.nodeSortExt vt = .int ∧
      ((stNew.toNat = 1 ∧ v0.toNat = vt ∧ v1.toInt = kv ∧ v2 = 0#64) ∨
       (stNew.toNat = 2 ∧ v0.toNat = vt ∧ v1.toInt = kv + 1 ∧ v2 = 1#64 ∧
        RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1) ++ [(vt, kv, false)])))) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      (dfsIdx.set sp childBv) ((dfsSt.set (sp - 1) stNew).set sp 0#64)
      (((pathWs.set (3 * dIdx) v0).set (3 * dIdx + 1) v1).set (3 * dIdx + 2) v2)
      (sp + 1) dep' := by
  obtain ⟨_, _, hdir01, _, hpos⟩ := hinv; obtain ⟨hroot0, hbounds, hchain, _⟩ := hpos hspPos
  have hsp1Lt : sp - 1 < sp := Nat.sub_lt hspPos (by decide)
  have hsp1Lt32 : sp - 1 < 32 := Nat.lt_trans hsp1Lt hspLt
  have hsp1Ne : sp - 1 ≠ sp := Nat.ne_of_lt hsp1Lt
  have hpAt := bb_pw_set3_at (v0 := v0) (v1 := v1) (v2 := v2) hpwL (hdIdxEq.symm ▸ hsp1Lt32)
  refine ⟨Nat.succ_le_of_lt hspLt, hdep'.symm ▸ Nat.le_of_lt hspLt, ?_,
    fun h => absurd h (Nat.succ_ne_zero sp), fun _ => ⟨?_, ?_, ?_, Or.inl ⟨?_, by
      rw [Nat.add_sub_cancel, hdep']⟩⟩⟩
  · intro k hk
    by_cases hke : k = dIdx
    · subst hke; rwa [hpAt.2.2]
    · have hkLt : k < dIdx :=
        Nat.lt_of_le_of_ne (by rw [hdIdxEq]; exact Nat.le_sub_one_of_lt (hdep' ▸ hk)) hke
      rw [(bb_pw_set3_same hkLt).2.2]
      exact hdir01 k (by split <;> first | exact hkLt | exact Nat.lt_succ_of_lt hkLt)
  · rw [cpc_getD_set_ne (Nat.ne_of_lt hspPos)]; exact hroot0
  · intro j hj
    by_cases hje : j = sp
    · subst hje; rw [cpc_getD_set_eq (hdiL.symm ▸ hspLt),
        cpc_getD_set_eq (by rw [List.length_set, hdsL]; exact hspLt)]; exact ⟨hchildLt, by decide⟩
    · have hjLt : j < sp := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hje
      rw [cpc_getD_set_ne hje, cpc_getD_set_ne hje]
      by_cases hjt : j = sp - 1
      · subst hjt; rw [cpc_getD_set_eq (hdsL.symm ▸ hsp1Lt32)]
        exact ⟨(hbounds (sp - 1) hsp1Lt).1, hstLe2⟩
      · rw [cpc_getD_set_ne hjt]; exact hbounds j hjLt
  · intro j hj
    have hjLt : j < sp := Nat.lt_of_succ_lt_succ hj
    by_cases hje : j = sp - 1
    · subst hje; rw [cpc_getD_set_ne hsp1Ne, cpc_getD_set_ne hsp1Ne,
        cpc_getD_set_eq (hdsL.symm ▸ hsp1Lt32)]
      rcases htopNew with ⟨ht, hvt, hvi, hst⟩
      refine ⟨ht, hvt, hvi, ?_⟩
      let pw' := ((pathWs.set (3 * dIdx) v0).set (3 * dIdx + 1) v1).set (3 * dIdx + 2) v2
      have hp0 : pw'.getD (3 * (sp - 1)) 0#64 = v0 := hdIdxEq ▸ hpAt.1
      have hp1 : pw'.getD (3 * (sp - 1) + 1) 0#64 = v1 := hdIdxEq ▸ hpAt.2.1
      have hp2 : pw'.getD (3 * (sp - 1) + 2) 0#64 = v2 := hdIdxEq ▸ hpAt.2.2
      rcases hst with ⟨hs1, hv0, hv1, hv2⟩ | ⟨hs2, hv0, hv1, hv2, hL⟩
      · exact Or.inl ⟨hs1, hp0.symm ▸ hv0, hp1.symm ▸ hv1, hp2.symm ▸ hv2⟩
      · exact Or.inr ⟨hs2, hp0.symm ▸ hv0, hp1.symm ▸ hv1, hp2.symm ▸ hv2,
          by rw [bbPath_congr (fun k hk => bb_pw_set3_same (hdIdxEq.symm ▸ hk))]; exact hL⟩
    · have hjLt1 : j < sp - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hjLt) hje
      have hj1Lt : j + 1 < sp := by
        have := Nat.add_lt_add_right hjLt1 1; rwa [Nat.sub_add_cancel hspPos] at this
      have hch := hchain j hj1Lt; dsimp only at hch ⊢
      rw [cpc_getD_set_ne (Nat.ne_of_lt hjLt), cpc_getD_set_ne (Nat.ne_of_lt hjLt),
        cpc_getD_set_ne hje]
      rcases bb_pw_set3_same (hdIdxEq.symm ▸ hjLt1) with ⟨hp0, hp1, hp2⟩
      rw [hp0, hp1, hp2, bbPath_congr (fun k hk =>
        bb_pw_set3_same (hdIdxEq.symm ▸ Nat.lt_trans hk hjLt1))]; exact hch
  · rw [Nat.add_sub_cancel, cpc_getD_set_eq (by rw [List.length_set, hdsL]; exact hspLt)]; rfl
private theorem bbSynDfsInv_push_left {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    {varTidBv kval lidxBv : BitVec 64}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hspLt : sp < 32)
    (hdiL : dfsIdx.length = 32) (hdsL : dfsSt.length = 32) (hpwL : pathWs.length = 96)
    (hph0 : (dfsSt.getD (sp - 1) 0#64).toNat = 0)
    (htagNe : auxRd32 cert (treeBase + 24 * (dfsIdx.getD (sp - 1) 0#64).toNat) ≠ 0#64)
    (hvtEq : varTidBv.toNat = bbNodeVarTid cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hkvEq : kval.toInt =
      bbNodeKval in0 cert d.prob d.cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hlidxLt : lidxBv.toNat < nNodes)
    (hvtLt : varTidBv.toNat < d.nNodes) (hvtInt : d.nodeSortExt varTidBv.toNat = .int) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      (dfsIdx.set sp lidxBv) ((dfsSt.set (sp - 1) 1#64).set sp 0#64)
      (((pathWs.set (3 * depth) varTidBv).set (3 * depth + 1) kval).set (3 * depth + 2) 0#64)
      (sp + 1) (depth + 1) := by
  have hdepEq : depth = sp - 1 := by
    rcases (hinv.2.2.2.2 hspPos).2.2.2 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact h
    · exact absurd (hph0.symm.trans h1) (by decide)
    · exact absurd (hph0.symm.trans h2) (by decide)
  exact bbSynDfsInv_push_common (dIdx := depth) (stNew := 1#64)
    (by simpa only [↓reduceIte] using hinv) hspPos hspLt hdepEq
    (hdepEq.symm ▸ Nat.sub_add_cancel hspPos) hdiL hdsL hpwL (by decide) hlidxLt (Or.inl rfl)
    ⟨htagNe, by rwa [← hvtEq], by rwa [← hvtEq], Or.inl ⟨rfl, hvtEq, hkvEq, rfl⟩⟩
private theorem bbSynDfsInv_push_right {d : DagView} {in0 cert : List UInt8}
    {treeBase nNodes rootIdx : Nat} {premTerms : List TermId} {concl : TermId}
    {dfsIdx dfsSt pathWs : List (BitVec 64)} {sp depth : Nat}
    {varTidBv kval1 ridxBv : BitVec 64}
    (hinv : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp depth)
    (hspPos : 0 < sp) (hspLt : sp < 32)
    (hdiL : dfsIdx.length = 32) (hdsL : dfsSt.length = 32) (hpwL : pathWs.length = 96)
    (hph1 : (dfsSt.getD (sp - 1) 0#64).toNat = 1)
    (htagNe : auxRd32 cert (treeBase + 24 * (dfsIdx.getD (sp - 1) 0#64).toNat) ≠ 0#64)
    (hvtEq : varTidBv.toNat = bbNodeVarTid cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat)
    (hkv1Eq : kval1.toInt =
      bbNodeKval in0 cert d.prob d.cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat + 1)
    (hridxLt : ridxBv.toNat < nNodes)
    (hvtLt : varTidBv.toNat < d.nNodes) (hvtInt : d.nodeSortExt varTidBv.toNat = .int) :
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      (dfsIdx.set sp ridxBv) ((dfsSt.set (sp - 1) 2#64).set sp 0#64)
      (((pathWs.set (3 * (depth - 1)) varTidBv).set (3 * (depth - 1) + 1) kval1).set
        (3 * (depth - 1) + 2) 1#64) (sp + 1) depth := by
  have ⟨hdepEq, hLeft⟩ : depth = sp ∧ RawBbSubtreeOk d premTerms concl (bbPath pathWs (sp - 1) ++
      [(bbNodeVarTid cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat,
        bbNodeKval in0 cert d.prob d.cert treeBase (dfsIdx.getD (sp - 1) 0#64).toNat, false)]) := by
    rcases (hinv.2.2.2.2 hspPos).2.2.2 with ⟨h0, _⟩ | ⟨_, hd, _, hL⟩ | ⟨h2, _⟩
    · exact absurd (hph1.symm.trans h0) (by decide)
    · exact ⟨hd, hL⟩
    · exact absurd (hph1.symm.trans h2) (by decide)
  have hinv' : BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl
      dfsIdx dfsSt pathWs sp (if (2#64 : BitVec 64) = 1#64 then depth - 1 else depth - 1 + 1) := by
    simpa only [show ((2#64 : BitVec 64) = 1#64) ↔ False by decide, ↓reduceIte,
      Nat.sub_add_cancel (hdepEq.symm ▸ hspPos)] using hinv
  exact bbSynDfsInv_push_common (dIdx := depth - 1) (stNew := 2#64) hinv' hspPos hspLt
    (congrArg (· - 1) hdepEq) hdepEq hdiL hdsL hpwL (by decide) hridxLt (Or.inr rfl)
    ⟨htagNe, by rwa [← hvtEq], by rwa [← hvtEq], Or.inr ⟨rfl, hvtEq, hkv1Eq, rfl, hLeft⟩⟩
private theorem bb_kval_props {in0 cert : List UInt8} {p : Prob} {c : Cert}
    {treeBase idx : Nat} {mag sgn kval : BitVec 64}
    (hmagLt : mag.toNat < 0x10000000000000)
    (hmagEq : mag =
      if (auxRd32 cert (treeBase + 24 * idx + 8)).toNat < p.header.nLit.toNat then
        u64AtByteOff in0 p.header.layout.litOff (auxRd32 cert (treeBase + 24 * idx + 8)).toNat
      else
        u64AtByteOff cert c.header.layout.litXOff
          ((auxRd32 cert (treeBase + 24 * idx + 8)).toNat - p.header.nLit.toNat))
    (hsgnEq : sgn = auxRd32 cert (treeBase + 24 * idx + 12))
    (hkval : kval = if sgn = 0#64 then mag else -mag) :
    kval.toInt = bbNodeKval in0 cert p c treeBase idx ∧
    (kval + (1 : BitVec 64)).toInt = bbNodeKval in0 cert p c treeBase idx + 1 := by
  have hmagInt : mag.toInt = (mag.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmagLt (by decide))
      (by decide))
  have hmagI : (mag.toNat : Int) < 0x10000000000000 := Int.ofNat_lt.mpr hmagLt
  have hmag0 : (0 : Int) ≤ (mag.toNat : Int) := Int.natCast_nonneg _
  have hnegInt : (-mag).toInt = -(mag.toNat : Int) := by
    rw [bv64_neg_toInt_exact (Int.lt_of_lt_of_le (by decide) (hmagInt.symm ▸ hmag0))
      (hmagInt.symm ▸ Int.lt_trans hmagI (by decide)), hmagInt]
  have hkeq : kval.toInt = bbNodeKval in0 cert p c treeBase idx := by
    unfold bbNodeKval; dsimp only; rw [← hmagEq, ← hsgnEq, hkval]
    by_cases h0 : sgn = 0#64 <;> simp [h0, hmagInt, hnegInt]
  refine ⟨hkeq, ?_⟩
  have hbnd : -0x10000000000000 ≤ kval.toInt ∧ kval.toInt < 0x10000000000000 := by
    by_cases h0 : sgn = 0#64 <;> simp only [h0, ↓reduceIte] at hkval <;> rw [hkval]
    · exact ⟨hmagInt.symm ▸ Int.le_trans (by decide) hmag0, hmagInt.symm ▸ hmagI⟩
    · exact ⟨hnegInt.symm ▸ Int.le_of_lt (Int.neg_lt_neg hmagI),
        hnegInt.symm ▸ Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg hmag0) (by decide)⟩
  change (kval + 1#64).toInt = _
  rw [bv64_add_toInt_exact (Int.le_trans (by decide) (Int.add_le_add_right hbnd.1 1))
    (Int.lt_trans (Int.add_lt_add_right hbnd.2 1) (by decide)), hkeq]; rfl
private theorem bb_lit_bases_eq {in0 cert : List UInt8}
    (hpf : RawProbFramed in0) (hcf : RawCertFramed cert) :
    let ph := probHdrAt in0; let ch := certHdrAt cert
    let pPool : BitVec 64 :=
      (64 : BitVec 64) + (((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms) +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : BitVec 64))
    let cPool : BitVec 64 :=
      (64 : BitVec 64) + (((BitVec.setWidth 64 ch.n_sorts_x + BitVec.setWidth 64 ch.n_syms_x) +
        BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : BitVec 64))
    (((pPool + (BitVec.setWidth 64 ph.n_pool <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
      ~~~(7 : BitVec 64)) = BitVec.ofNat 64 ph.toWire.layout.litOff ∧
    (((cPool + (BitVec.setWidth 64 ch.n_pool_x <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
      ~~~(7 : BitVec 64)) = BitVec.ofNat 64 ch.toWire.layout.litXOff := by
  dsimp only; have hpb := probLayout_bounds hpf; have hcb := certLayout_bounds hcf
  dsimp only at hpb hcb
  have h1 : (64 : BitVec 64) + (((BitVec.setWidth 64 (probHdrAt in0).n_sorts +
      BitVec.setWidth 64 (probHdrAt in0).n_syms) + BitVec.setWidth 64 (probHdrAt in0).n_nodes) <<<
      (4 : BitVec 64)) = BitVec.ofNat 64 (probHdrAt in0).toWire.layout.poolOff := by
    rw [hpb.2.2.2.1]; exact bv64_hdr_off3_eq _ _ _
  have h2 : (64 : BitVec 64) + (((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
      BitVec.setWidth 64 (certHdrAt cert).n_syms_x) +
      BitVec.setWidth 64 (certHdrAt cert).n_nodes_x) <<< (4 : BitVec 64)) =
      BitVec.ofNat 64 (certHdrAt cert).toWire.layout.poolXOff := by
    rw [hcb.2.2.2.1]; exact bv64_hdr_off3_eq _ _ _
  have hbnd3 : ∀ (a b c : BitVec 32), 64 + 16 * (a.toNat + b.toNat + c.toNat) < 2 ^ 44 :=
    fun a b c => Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add (Nat.add_lt_add a.isLt b.isLt) c.isLt) (by decide)) 64) (by decide)
  rw [h1, h2]
  exact ⟨hpb.2.2.2.2.2.2.1 ▸ cpc_bv64_align8_add_shl2 _ (by rw [hpb.2.2.2.1]; exact hbnd3 _ _ _),
    hcb.2.2.2.2.2.2.1 ▸ cpc_bv64_align8_add_shl2 _ (by rw [hcb.2.2.2.1]; exact hbnd3 _ _ _)⟩
private abbrev BbDfsLoopMem (in0Ptr certPtr workPtr baseW : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff remScr : Nat) (factWs : List (BitVec 32))
    (Fbb : Mem 64 → Prop) (di ds pw : List (BitVec 64)) (ml : Mem 64) : Prop :=
  di.length = 32 ∧ ds.length = 32 ∧ pw.length = 96 ∧
  (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr stBs ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 factOff) factWs ⋆
    array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
    array (t := i64) (baseW + 512#64) pw ⋆
    region (baseW + 1280#64) (remScr - 1280) ⋆ Fbb) ml
private theorem bb_subwork_carve {in0Ptr certPtr workPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {ws : CpcWork} {F : Mem 64 → Prop} {m : Mem 64}
    (_hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (hge2048 : 2048 ≤ workLen.toNat -
      (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
        ws ⋆ F) m) :
    let wl := computeWorkLayout p.header.nNodes.toNat c.header
    let remScr := workLen.toNat - wl.scratchOff
    let baseW := workPtr + BitVec.ofNat 64 wl.scratchOff
    ∃ (di ds pw : List (BitVec 64)) (Fbb : Mem 64 → Prop),
      BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
        wl.factOff remScr ws.fact Fbb di ds pw m ∧
      ∀ (di' ds' pw' : List (BitVec 64)) (m' : Mem 64),
        BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
          wl.factOff remScr ws.fact Fbb di' ds' pw' m' →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m' := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let baseW := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hrem64 : remScr ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt)
  have hmU := hm; unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hmU
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hmU
  rw [sep_emp] at hmU; let Fbb : Mem 64 → Prop :=
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F
  obtain ⟨di, hdiL, h2⟩ := region_carve_array64_frame (cnt := 32)
    (Nat.le_trans (by decide) hge2048) hrem64
    (show (region baseW remScr ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
      ws.fact ⋆ Fbb)) m by dsimp only [baseW, remScr, wl, Fbb]; fperm hmU)
  rw [array64_eq_array] at h2
  obtain ⟨ds, hdsL, h3⟩ := region_carve_array64_frame (cnt := 32)
    (Nat.le_trans (by decide : 8 * 32 ≤ 2048 - 256) (Nat.sub_le_sub_right hge2048 256))
    (Nat.le_trans (Nat.sub_le _ _) hrem64)
    (show (region (baseW + 256#64) (remScr - 256) ⋆ (array (t := i64) baseW di ⋆
      bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m by fperm h2)
  rw [ptr_add_ofNat_assoc baseW 256 256, Nat.sub_sub, array64_eq_array] at h3
  obtain ⟨pw, hpwL, h4⟩ := region_carve_array64_frame (cnt := 96)
    (Nat.le_trans (by decide : 8 * 96 ≤ 2048 - 512) (Nat.sub_le_sub_right hge2048 512))
    (Nat.le_trans (Nat.sub_le _ _) hrem64)
    (show (region (baseW + 512#64) (remScr - 512) ⋆ (array (t := i64) baseW di ⋆
      array (t := i64) (baseW + 256#64) ds ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
      ws.fact ⋆ Fbb)) m by fperm h3)
  rw [ptr_add_ofNat_assoc baseW 512 768, Nat.sub_sub, array64_eq_array] at h4
  refine ⟨di, ds, pw, Fbb, ⟨hdiL, hdsL, hpwL, by fperm h4⟩,
    fun di' ds' pw' m' ⟨hdi'L, hds'L, hpw'L, hm'⟩ => ?_⟩
  have hg : (((region baseW 256 ⋆ region (baseW + 256#64) 256) ⋆ region (baseW + 512#64) 768) ⋆
      region (baseW + 1280#64) (remScr - 1280) ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb) m' := by
    simp only [← array64_eq_array] at hm'
    sep_frame hm' using [
      fun m'' => array64_to_region_len (a := baseW) (m := m'') hdi'L (by decide),
      fun m'' => array64_to_region_len (a := baseW + 256#64) (m := m'') hds'L (by decide),
      fun m'' => array64_to_region_len (a := baseW + 512#64) (m := m'') hpw'L (by decide)]
  rw [region_merge_of_sum rfl (show 256 + 256 = 512 from rfl) (by decide),
    region_merge_of_sum rfl (show 512 + 768 = 1280 from rfl) (by decide)] at hg
  have hh : ((region baseW 1280 ⋆ region (baseW + 1280#64) (remScr - 1280)) ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ Fbb)) m' := by fperm hg
  rw [region_merge_of_sum rfl (Nat.add_sub_of_le (Nat.le_trans (by decide) hge2048)) hrem64] at hh
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL]
  rw [sep_emp]; dsimp only [Fbb, baseW, remScr] at hh; fperm hh
private theorem sep_dfs_arr3 {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    (P5 ⋆ P6 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P8 ⋆ P9)) m := by fperm h
private theorem sep_dfs_arr3_back {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P5 ⋆ P6 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P8 ⋆ P9)) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m := by fperm h
private theorem sep_dfs_leaf {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ (P5 ⋆ P6 ⋆ P9)) m := by fperm h
private theorem sep_dfs_leaf_back {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P7 ⋆ P8 ⋆ (P5 ⋆ P6 ⋆ P9)) m) :
    (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m := by fperm h
private theorem sep_dfs_bufs {P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {m : Mem 64}
    (h1 : P1 = bytes in0Ptr in0) (h2 : P2 = bytes certPtr cert)
    (h : (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8 ⋆ P9) m) :
    ∃ R, (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
  subst h1 h2; unfold cpcBufs; simp only [↓reduceIte]; fperm h
private theorem cpc_bb_active_ctx_props {P : Prop}
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hk : let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
      let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
      let ph := probHdrAt in0; let ch := certHdrAt cert
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes →
      RawProbFramed in0 → in0Ptr.toNat + in0.length < 2 ^ 64 →
      RawCertFramed cert → certPtr.toNat + cert.length < 2 ^ 64 →
      workPtr.toNat + workLen.toNat < 2 ^ 64 → wl.totalBytes ≤ workLen.toNat →
      p.header = ph.toWire → c.header = ch.toWire → totNodes < 2 ^ 32 → d.nNodes = totNodes →
      p.header.layout.litOff + 8 * p.header.nLit.toNat ≤ in0.length →
      c.header.layout.litXOff + 8 * c.header.nLitX.toNat ≤ cert.length →
      c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length →
      stepOff + 4 * pos + 16 ≤ cert.length →
      4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length →
      s.header.opc = UInt16.ofNat (sh.opc_flags &&& 0xFFFF#32).toNat →
      ((sh.opc_flags >>> 16) = 0#32 ↔ s.header.flags = 0) →
      sh.n_prem = s.header.nPrem.toBitVec → sh.n_arg = s.header.nArg.toBitVec →
      stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) →
      ws.state.in0_ptr = in0Ptr → ws.state.cert_ptr = certPtr →
      ws.state.work_len = workLen → ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff →
      ws.state.total_nodes = BitVec.ofNat 32 totNodes →
      (BitVec.setWidth 64 ch.aux_bytes).toNat = c.header.auxBytes.toNat →
      (∀ nid, nid < totNodes →
        (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
        (rawNodeSpack in0 cert nid = 0x0000000100000000#64 → d.nodeSortExt nid = .int)) →
      P) : P := by
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  rcases hact with ⟨hctx, hworkFit, hwlLe, _, _, _, _, _, _, _, _, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; dsimp only at hinv
  have hdagCopy := hctx.1; unfold RawDagFramed at hdagCopy; simp only [↓reduceIte] at hdagCopy
  have hpb := probLayout_bounds hdagCopy.1; dsimp only at hpb; rw [← hinv.2.2.1] at hpb
  have hcb := certLayout_bounds hu.1; dsimp only at hcb; rw [← hinv.2.2.2.1] at hcb
  have hshF := stepHdr_fields_of_toWire hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdN : ({ prob := p, cert := c } : DagView).nNodes =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    unfold DagView.nNodes; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have htotN32' : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := hdN ▸ hu.2.2.1
  have hstepOff4 : c.header.layout.stepOff = 4 * (c.header.layout.stepOff / 4) := by
    have h := (Nat.div_add_mod c.header.layout.stepOff 4).symm
    rw [hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.add_zero] at h; exact h
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4 + pos)) :=
    by rw [hstepPtr, Nat.mul_add, ← hstepOff4]
  have hpLitEnd : p.header.layout.litOff + 8 * p.header.nLit.toNat ≤ in0.length := by
    rw [← hpb.2.2.2.2.2.2.2.1]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.1)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hcLitEnd : c.header.layout.litXOff + 8 * c.header.nLitX.toNat ≤ cert.length := by
    rw [← hcb.2.2.2.2.2.2.2.1, ← hcb.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hcb.2.2.2.2.2.2.2.2.2.1)
      (Nat.le_trans (Nat.le_add_right _ _) hcb.2.2.2.2.2.2.2.2.2.2.2.1)
  have htotBv : ws.state.total_nodes =
      BitVec.ofNat 32 (p.header.nNodes.toNat + c.header.nNodesX.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32', hu.2.2.2.2.2.2.2.2.2.2.2.2.1, hdN])
  exact hk hctx hdagCopy.1 hdagCopy.2.1 hu.1 hu.2.1 hworkFit hwlLe hinv.2.2.1 hinv.2.2.2.1
    htotN32' hdN hpLitEnd hcLitEnd hu.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hshF.1 hshF.2.2.1
    (by rw [hshF.2.2.2.2.1]) (by rw [hshF.2.2.2.2.2]) hstepSub hu.2.2.2.2.2.2.2.1
    hu.2.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.2.2.1 htotBv
    (by have : (certHdrAt cert).toWire.auxBytes.toNat = (certHdrAt cert).aux_bytes.toNat := rfl
        rw [bv32_setWidth64_toNat, ← this, ← hinv.2.2.2.1])
    fun nid hnid => by
      have hnp := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 nid
        (by rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdN]; exact hnid)
      exact ⟨hnp.1, hnp.2.2.2.1.mp⟩
private theorem wp_store_di {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {baseW : BitVec 64} {di ds pw : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m) (hi : idx < di.length) (hval : val.val = w)
    (hptr : ptr.val = baseW + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) baseW (di.set idx w) ⋆
      array (t := i64) (baseW + 256#64) ds ⋆ array (t := i64) (baseW + 512#64) pw ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m :=
  wp_store_arr64_at (by fperm hm) hi hval hptr fun m' hm' => hcont m' (by fperm hm')
private theorem wp_store_ds {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {baseW : BitVec 64} {di ds pw : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m) (hi : idx < ds.length) (hval : val.val = w)
    (hptr : ptr.val = (baseW + 256#64) + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) (ds.set idx w) ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m :=
  wp_store_arr64_at (by fperm hm) hi hval hptr fun m' hm' => hcont m' (by fperm hm')
private theorem wp_store_pw {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {baseW : BitVec 64} {di ds pw : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop}
    {val ptr : Arg Val i64} {w : BitVec 64} {cont : Expr Val Cont rs}
    (hm : (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) pw ⋆ R) m) (hi : idx < pw.length) (hval : val.val = w)
    (hptr : ptr.val = (baseW + 512#64) + BitVec.ofNat 64 (8 * idx))
    (hcont : ∀ m', (array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆
      array (t := i64) (baseW + 512#64) (pw.set idx w) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) val ptr cont) m :=
  wp_store_arr64_at (by fperm hm) hi hval hptr fun m' hm' => hcont m' (by fperm hm')
private theorem bb_slot_mul8_eqs {P : Prop} (baseW spBv dBv : BitVec 64)
    (hspPos : 0 < spBv.toNat) (hspLt : spBv.toNat < 32) (hdLt : dBv.toNat < 32)
    (hk : (baseW + 256#64) + (spBv - (1 : Val i64)) * (8 : Val i64) =
        (baseW + 256#64) + BitVec.ofNat 64 (8 * (spBv.toNat - 1)) →
      baseW + spBv * (8 : Val i64) = baseW + BitVec.ofNat 64 (8 * spBv.toNat) →
      (baseW + 256#64) + spBv * (8 : Val i64) =
        (baseW + 256#64) + BitVec.ofNat 64 (8 * spBv.toNat) →
      (baseW + 512#64) + (dBv * (3 : Val i64)) * (8 : Val i64) =
        (baseW + 512#64) + BitVec.ofNat 64 (8 * (3 * dBv.toNat)) →
      (baseW + 512#64) + (dBv * (3 : Val i64) + (1 : Val i64)) * (8 : Val i64) =
        (baseW + 512#64) + BitVec.ofNat 64 (8 * (3 * dBv.toNat + 1)) →
      (baseW + 512#64) + (dBv * (3 : Val i64) + (2 : Val i64)) * (8 : Val i64) =
        (baseW + 512#64) + BitVec.ofNat 64 (8 * (3 * dBv.toNat + 2)) → P) : P := by
  have hs1 := cpc_bv64_sub1_toNat hspPos
  have hsp96 : spBv.toNat < 96 := Nat.lt_trans hspLt (by decide)
  exact bb_d3_mul8_eqs (baseW + 512#64) dBv hdLt fun hp0 hp1 hp2 =>
    hk (congrArg _ (by
      rw [bb_bv64_mul8_ofNat (hs1.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hsp96), hs1]))
      (congrArg _ (bb_bv64_mul8_ofNat hsp96)) (congrArg _ (bb_bv64_mul8_ofNat hsp96)) hp0 hp1 hp2
private theorem cpc_bb_lit_and_scratch_props {P : Prop} {in0Ptr certPtr workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert}
    (hpf : RawProbFramed in0) (hcf : RawCertFramed cert)
    (hpHdr : p.header = (probHdrAt in0).toWire) (hcHdr : c.header = (certHdrAt cert).toWire)
    (htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32)
    (hwlLe : (computeWorkLayout p.header.nNodes.toNat c.header).totalBytes ≤ workLen.toNat)
    (hsw2048B :
      2048 ≤ (((workLen - BitVec.ofNat 64
        (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) >>> (3 : BitVec 64)) <<<
        (3 : BitVec 64)).toNat)
    (hk : let ph := probHdrAt in0; let ch := certHdrAt cert
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      2048 ≤ workLen.toNat - wl.scratchOff → in0Ptr +
        (((((64 : BitVec 64) + (((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms) +
          BitVec.setWidth 64 ph.n_nodes) <<< (4 : BitVec 64))) +
          (BitVec.setWidth 64 ph.n_pool <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
          ~~~(7 : BitVec 64)) = in0Ptr + BitVec.ofNat 64 p.header.layout.litOff →
      certPtr +
        (((((64 : BitVec 64) + (((BitVec.setWidth 64 ch.n_sorts_x +
          BitVec.setWidth 64 ch.n_syms_x) + BitVec.setWidth 64 ch.n_nodes_x) <<< (4 : BitVec 64))) +
          (BitVec.setWidth 64 ch.n_pool_x <<< (2 : BitVec 64))) + (7 : BitVec 64)) &&&
          ~~~(7 : BitVec 64)) = certPtr + BitVec.ofNat 64 c.header.layout.litXOff →
      (BitVec.setWidth 64 ph.n_lit).toNat = p.header.nLit.toNat →
      (BitVec.setWidth 64 ph.n_lit + BitVec.setWidth 64 ch.n_lit_x).toNat =
        p.header.nLit.toNat + c.header.nLitX.toNat → P) : P := by
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  have hscrLe := Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header
    htotN32).2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrLt64 : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrLe workLen.isLt
  have hsubN : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = workLen.toNat - wl.scratchOff := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [bv64_ofNat_toNat_of_lt hscrLt64]; exact hscrLe)), bv64_ofNat_toNat_of_lt hscrLt64]
  have hdivLe := Nat.div_mul_le_self (workLen.toNat - wl.scratchOff) 8
  change 2048 ≤ (((workLen - BitVec.ofNat 64 _) >>> (3 : Nat)) <<< (3 : Nat)).toNat at hsw2048B
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsubN, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdivLe
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt))] at hsw2048B
  rcases bb_lit_bases_eq hpf hcf with ⟨hpLitBv, hcLitBv⟩
  have hpNL : (BitVec.setWidth 64 (probHdrAt in0).n_lit).toNat = p.header.nLit.toNat := by
    rw [bv32_setWidth64_toNat, ← show (probHdrAt in0).toWire.nLit.toNat =
      (probHdrAt in0).n_lit.toNat from rfl, ← hpHdr]
  have hcNL : (BitVec.setWidth 64 (certHdrAt cert).n_lit_x).toNat = c.header.nLitX.toNat := by
    rw [bv32_setWidth64_toNat, ← show (certHdrAt cert).toWire.nLitX.toNat =
      (certHdrAt cert).n_lit_x.toNat from rfl, ← hcHdr]
  have hsum64 : p.header.nLit.toNat + c.header.nLitX.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add p.header.nLit.toBitVec.isLt c.header.nLitX.toBitVec.isLt)
      (by decide)
  exact hk (Nat.le_trans hsw2048B hdivLe) (by rw [hpLitBv, ← hpHdr]) (by rw [hcLitBv, ← hcHdr])
    hpNL (by rw [BitVec.toNat_add, hpNL, hcNL, Nat.mod_eq_of_lt hsum64])
private theorem cpc_bb_tree_bounds {P : Prop} {certPtr : BitVec 64}
    {auxOff auxBytes treeOffN nNodesN rootIdxN : Nat} {auxBytesBv : BitVec 64}
    (hauxBv : auxBytesBv.toNat = auxBytes)
    (hto32 : treeOffN < 2 ^ 32) (hnn32 : nNodesN < 2 ^ 32) (hri32 : rootIdxN < 2 ^ 32)
    (hnnMaxB : (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)).toNat ≤ 0x04000000)
    (hriLtB : (BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)).toNat <
      (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)).toNat)
    (htoLeB : (BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)).toNat ≤ auxBytesBv.toNat)
    (htreeLenB : (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN) * (24 : BitVec 64)).toNat ≤
      (auxBytesBv - BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)).toNat)
    (hk : let toBv := BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)
      let nnBv := BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN)
      let riBv := BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)
      toBv.toNat = treeOffN → nnBv.toNat = nNodesN → riBv.toNat = rootIdxN →
      nNodesN ≤ 0x04000000 → rootIdxN < nNodesN →
      treeOffN ≤ auxBytes → 24 * nNodesN ≤ auxBytes - treeOffN →
      certPtr + BitVec.ofNat 64 auxOff + toBv = certPtr + BitVec.ofNat 64 (auxOff + treeOffN) →
      P) : P := by
  have hsw : ∀ {x : Nat}, x < 2 ^ 32 → (BitVec.setWidth 64 (BitVec.ofNat 32 x)).toNat = x :=
    fun hx => by rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have h1 := hsw hto32; have h2 := hsw hnn32; have h3 := hsw hri32
  have hnM : nNodesN ≤ 0x04000000 := h2 ▸ hnnMaxB
  have hri : rootIdxN < nNodesN := h3 ▸ h2 ▸ hriLtB
  have hto : treeOffN ≤ auxBytes := hauxBv ▸ h1 ▸ htoLeB
  have htL : 24 * nNodesN ≤ auxBytes - treeOffN := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr htoLeB), hauxBv, h1] at htreeLenB
    have hm24 : (BitVec.setWidth 64 (BitVec.ofNat 32 nNodesN) * (24 : BitVec 64)).toNat =
        24 * nNodesN := by
      have hlt64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 24 hnM) (by decide : _ < 2 ^ 64)
      rw [bb_bv64_mul_small (by rw [h2]; exact hlt64), h2, Nat.mul_comm 24]; rfl
    rwa [hm24] at htreeLenB
  exact hk h1 h2 h3 hnM hri hto htL (by
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN) = BitVec.ofNat 64 treeOffN from
      BitVec.eq_of_toNat_eq (by rw [h1, bv64_ofNat_toNat_of_lt (Nat.lt_trans hto32 (by decide))])]
    exact ptr_add_ofNat_assoc certPtr auxOff treeOffN)
private theorem bb_step_arg_fit (k : Nat) {stepOff pos nPrem nArg len : Nat}
    (hk : k ≤ 2) (hnArg : nArg = 3)
    (hnext : 4 * (stepOff / 4 + pos + 4 + nPrem + nArg) ≤ len) :
    4 * (stepOff / 4 + pos + (4 + nPrem + k)) + 4 ≤ len := by
  have heq : stepOff / 4 + pos + (4 + nPrem + k) = stepOff / 4 + pos + 4 + nPrem + k := by
    simp only [Nat.add_assoc]
  rw [heq, show 4 * (stepOff / 4 + pos + 4 + nPrem + k) + 4 =
      4 * (stepOff / 4 + pos + 4 + nPrem + (k + 1)) by rw [← Nat.add_assoc, Nat.mul_succ]]
  exact Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.add_le_add_left (hnArg.symm ▸ Nat.succ_le_succ hk) _)) hnext
private theorem wp_bb_rd_tree32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8}
    {auxOff treeOff idx nNodes offN : Nat} {R : Mem 64 → Prop}
    (hptr : a0.val = certPtr + BitVec.ofNat 64 (auxOff + treeOff + 24 * idx))
    (hoff : a1.val.toNat = offN) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hidx : idx < nNodes) (htreeEnd : auxOff + treeOff + 24 * nNodes ≤ cert.length)
    (hoffLe : offN ≤ 20) (hm : (bytes certPtr cert ⋆ R) m)
    (hk : wp Γ Q X (k (auxRd32 cert (auxOff + treeOff + 24 * idx + offN), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) m := by
  have h24 : 24 * idx + (offN + 4) ≤ 24 * nNodes :=
    Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hoffLe 4) _)
      (show 24 * idx + 24 ≤ 24 * nNodes from
        Nat.mul_succ 24 idx ▸ Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hidx))
  exact wp_call_aux_rd32_off hAux hptr hoff hfit
    (by rw [Nat.add_assoc, Nat.add_assoc (auxOff + treeOff)]
        exact Nat.le_trans (Nat.add_le_add_left h24 _) htreeEnd) hm hk
private theorem bb_pw_lt {pw : List (BitVec 64)} {d r : Nat}
    (hpw : pw.length = 96) (hd : d < 32) (hr : r ≤ 2) : 3 * d + r < pw.length :=
  hpw.symm ▸ bb_3d_lt hd hr
private def BbDfsLoopPred (d : DagView) (in0Ptr certPtr workPtr baseW : BitVec 64)
    (in0 cert stBs : List UInt8) (factOff remScr treeBase nNodes rootIdx : Nat)
    (factWs : List (BitVec 32)) (premTerms : List TermId) (concl : TermId)
    (Fbb : Mem 64 → Prop) (sp dep : Nat) (ml : Mem 64) : Prop :=
  ∃ di ds pw,
    BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert stBs factOff remScr factWs Fbb di ds pw ml ∧
    BbSynDfsInv d in0 cert treeBase nNodes rootIdx premTerms concl di ds pw sp dep

local fc_recipe! bb_push6 (stNew dIdx dLt kv dir child) := "
  fsteps_straight; refine wp_store_ds hmArrL (idx := (spBv).toNat - 1) (w := $stNew)
    (hdsL.symm ▸ hsp1Lt32) rfl hpSt1 fun m1 hm1 => ?_
  fsteps_straight; refine wp_store_pw hm1 (idx := 3 * ($dIdx)) (w := varTidBv)
    (bb_pw_lt hpwL $dLt (r := 0) (by decide)) rfl hpPw0 fun m2 hm2 => ?_
  fsteps_straight; refine wp_store_pw hm2 (idx := 3 * ($dIdx) + 1) (w := $kv)
    (bb_pw_lt (by simp [hpwL]) $dLt (r := 1) (by decide)) rfl hpPw1 fun m3 hm3 => ?_
  fsteps_straight; refine wp_store_pw hm3 (idx := 3 * ($dIdx) + 2) (w := $dir)
    (bb_pw_lt (by simp [hpwL]) $dLt (r := 2) (by decide)) rfl hpPw2 fun m4 hm4 => ?_
  fsteps_straight; refine wp_store_di hm4 (idx := (spBv).toNat) (w := $child)
    (hdiL.symm ▸ hspLt32) rfl hpDiS fun m5 hm5 => ?_
  fsteps_straight; refine wp_store_ds hm5 (idx := (spBv).toNat) (w := 0#64)
    (by simp [hdsL, hspLt32]) rfl hpDsS fun m6 hm6 => ?_"

private c0_subexpr_slice! bbSubSlice from cpc_check_sub_lia_bb_body at []
  cut [kBbExit at [after_call "cpc_cert_aux_off", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_rd_u32", after_call "cpc_rd_u32", after_call "cpc_rd_u32",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_loop, body 0, to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, body 0],
       kBbTag0 at [after_call "cpc_cert_aux_off", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_rd_u32", after_call "cpc_rd_u32", after_call "cpc_rd_u32",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_loop, body 0, to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, entry,
         to_jnz, jnzT, to_jnz, jnzT, after_call "cpc_aux_rd32", to_group, entry, to_jnz, jnzT],
       kBbTagNe0 at [after_call "cpc_cert_aux_off", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_rd_u32", after_call "cpc_rd_u32", after_call "cpc_rd_u32",
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_loop, body 0, to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, entry,
         to_jnz, jnzT, to_jnz, jnzT, after_call "cpc_aux_rd32", to_group, entry, to_jnz, jnzF]]
public theorem cpc_check_sub_lia_bb_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAuxRd32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hLeaf : Γ.Has "cpc_check_bb_leaf" cpcCheckBbLeafSpec) :
    ∀ xs m Q X, cpcCheckSubLiaBbSpec xs m Q X → Func.wp Γ cpc_check_sub_lia_bb_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
     allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff
  let totNodes := p.header.nNodes.toNat + c.header.nNodesX.toNat
  let auxOff := c.header.layout.auxOff; let auxBytes := c.header.auxBytes.toNat
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ph := probHdrAt in0; let ch := certHdrAt cert
  have herr0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)
      m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  refine cpc_bb_active_ctx_props hstepPtr hact fun hctx hpf hin0Fit hcf hcertFit hworkFit hwlLe
    hpHdr hcHdr htotN32 hdNodesEq hpLitEnd hcLitEnd hauxFit hshEnd hnextLe hopcEq hflIff
    hshNPremBv hshNArgBv hstepPtrW hstIn0 hstCert hstWorkLen hstScrOff hstTotN hauxBytesBvN
    hnodeInt => ?_
  have hin0Le64 : in0.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hin0Fit)
  have hcertLe64 : cert.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  obtain ⟨Rcert, hmCert⟩ : ∃ R, (bytes certPtr cert ⋆ R) m := by fperm hm
  obtain ⟨Rin0, hmIn0⟩ : ∃ R, (bytes in0Ptr in0 ⋆ R) m := by fperm hm
  have hmPh := bytes_focus_probHdr hpf.1 hin0Le64 hmIn0
  have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 hmCert
  have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd hcertLe64 hmCert
  rw [← hstepPtr] at hmSh0; obtain ⟨Rst, hmSt⟩ := cpcWork_focus_state hm
  fsplit_wp bbSubSlice_eq
  refine wp_let_tail3 fun kBbExit kBbTag0 kBbTagNe0 hkBbExit hkBbTag0 hkBbTagNe0 => ?_
  unfold bbSubSlice; frecipe bb_st hmSt; frecipe bb_st hmSt; rw [hstIn0, hstCert]
  fsteps_straight; c0_hcall hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; rw [← hcHdr]
  frecipe bb_ch ch hmCh; iterate 4 (frecipe bb_sh sh hmSh0)
  rw [hshNPremBv, hshNArgBv]
  fguard_ok herr0M => hopcB; fguard_ok herr0M => hflB; fguard_ok herr0M => hnaB
  have hopcOk : s.header.opc = StepOp.subLia.toUInt16 := by
    dsimp only [sh, stepOff] at hopcEq hopcB; rw [hopcEq, hopcB]; rfl
  have hflOk : s.header.flags = 0 := hflIff.mp hflB
  have hnaEq3 : s.header.nArg.toNat = 3 := congrArg BitVec.toNat hnaB
  have haidx0 : ((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat =
      4 + s.header.nPrem.toNat := by
    change (4#64 + BitVec.setWidth 64 s.header.nPrem.toBitVec).toNat = _
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, bv32_setWidth64_toNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left s.header.nPrem.toBitVec.isLt 4)
        (by decide))]; rfl
  have haidxK : ∀ (j : Nat) (jv : Val i64), jv.toNat = j → j ≤ 2 →
      (((4 : Val i64) + BitVec.setWidth 64 s.header.nPrem.toBitVec) + jv).toNat =
        4 + s.header.nPrem.toNat + j := fun j jv hjv hj => by
    have hn32 : s.header.nPrem.toNat < 2 ^ 32 := s.header.nPrem.toBitVec.isLt
    rw [BitVec.toNat_add, haidx0, hjv, Nat.mod_eq_of_lt (Nat.lt_trans
      (Nat.add_lt_add (Nat.add_lt_add_left hn32 4) (Nat.lt_succ_of_le hj)) (by decide))]
  fsteps_straight; refine wp_call_rd_u32_off hRd32 hstepPtrW haidx0 hcertFit
    (bb_step_arg_fit 0 (by decide) hnaEq3 hnextLe) hmCert ?_
  fsteps_straight; refine wp_call_rd_u32_off hRd32 hstepPtrW (haidxK 1 _ rfl (by decide)) hcertFit
    (bb_step_arg_fit 1 (by decide) hnaEq3 hnextLe) hmCert ?_
  fsteps_straight; refine wp_call_rd_u32_off hRd32 hstepPtrW (haidxK 2 _ rfl (by decide)) hcertFit
    (bb_step_arg_fit 2 (by decide) hnaEq3 hnextLe) hmCert ?_
  generalize htoDef : u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat)) = treeOffN
  generalize hnnDef : u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)) = nNodesN
  generalize hriDef :
    u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)) = rootIdxN
  fguard_ok herr0M; fguard_ok herr0M => hnnMaxB; fguard_ok herr0M => hriLtB
  fguard_ok herr0M => htoLeB; fguard_ok herr0M => htreeLenB
  refine cpc_bb_tree_bounds (certPtr := certPtr) (auxOff := auxOff) hauxBytesBvN
    (htoDef ▸ u32AtBytes_lt _ _) (hnnDef ▸ u32AtBytes_lt _ _) (hriDef ▸ u32AtBytes_lt _ _)
    hnnMaxB hriLtB htoLeB htreeLenB fun htoBvN hnnBvN hriBvN hnnMax hriLt htoLe htreeLen
    htreePtrEq => ?_
  have htreeEndCert : auxOff + treeOffN + 24 * nNodesN ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸
      Nat.le_trans (Nat.add_le_add_left (bb_add_le_of_le_sub htoLe htreeLen) auxOff) hauxFit
  fsteps_straight; refine wp_loop_inv_same (ts := [i64])
    (fun x => x.1.toNat ≤ nNodesN) (fun x => nNodesN - x.1.toNat)
    (fun _ hJI => by fsteps_straight; exact hJI (0#64, ()) (Nat.zero_le _))
    (fun _ x hiLe ihI => ?_)
  rcases x with ⟨iBv, ⟨⟩⟩; dsimp only at hiLe
  fsteps_straight; refine wp_jnz_split' (fun hiLtB => ?_) (fun _hiGeB => ?_)
  · have hiLt : iBv.toNat < nNodesN := by have h1 := cpc_bv_ult_true hiLtB; rwa [hnnBvN] at h1
    have hi24 : (iBv * (24 : BitVec 64)).toNat = 24 * iBv.toNat := by
      have hlt64 : iBv.toNat * 24 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 24 (Nat.le_trans (Nat.le_of_lt hiLt) hnnMax))
          (by decide)
      rw [bb_bv64_mul_small hlt64, Nat.mul_comm 24]; rfl
    have h24Le : auxOff + treeOffN + 24 * iBv.toNat + 4 ≤ cert.length := by
      have h1 : 24 * iBv.toNat + 4 ≤ 24 * nNodesN :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 24) _)
          (Nat.mul_succ 24 iBv.toNat ▸ Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hiLt))
      rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left h1 _) htreeEndCert
    fsteps_straight; refine wp_call_aux_rd32_off hAuxRd32 htreePtrEq hi24 hcertFit h24Le hmCert ?_
    fguard_ok herr0M; fsteps_straight
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 :=
      cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt)
        (Nat.lt_of_le_of_lt hnnMax (by decide)))
    exact ihI (iBv + 1#64, ()) (by dsimp only; rw [hi1]; exact bb_sub_lt_succ hiLt)
      (by dsimp only; rw [hi1]; exact Nat.succ_le_of_lt hiLt)
  · frecipe bb_st hmSt; frecipe bb_st hmSt
    rw [hstWorkLen, hstScrOff]; fguard_ok herr0M => hsw2048B
    iterate 4 (frecipe bb_ph ph hmPh)
    iterate 4 (frecipe bb_ch ch hmCh)
    frecipe bb_ph ph hmPh; frecipe bb_ch ch hmCh
    frecipe bb_st hmSt; rw [hstScrOff]
    refine cpc_bb_lit_and_scratch_props (in0Ptr := in0Ptr) (certPtr := certPtr)
      hpf hcf hpHdr hcHdr htotN32 hwlLe hsw2048B fun hremGe2048 hpLitEq hcLitEq hphNLit
      htotLitsN => ?_
    rcases bb_subwork_carve hworkFit hremGe2048 hm with ⟨di0, ds0, pw0, Fbb, hmCarv0, hUnCarv⟩
    let baseW := workPtr + BitVec.ofNat 64 wl.scratchOff; let treeBase := auxOff + treeOffN
    let rootBv := BitVec.setWidth 64 (BitVec.ofNat 32 rootIdxN)
    have hinitArr := sep_dfs_arr3 hmCarv0.2.2.2
    have hdi0L := hmCarv0.1; have hds0L := hmCarv0.2.1; have hpw0L := hmCarv0.2.2.1
    fsteps_straight; refine wp_store_di hinitArr (idx := 0) (w := rootBv) (hdi0L.symm ▸ by decide)
      rfl rfl fun m0a hm0a => ?_
    fsteps_straight; refine wp_store_ds hm0a (idx := 0) (w := 0#64) (hds0L.symm ▸ by decide)
      rfl rfl fun m0 hm0b => ?_
    have hm0 : BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
        wl.factOff remScr ws.fact Fbb (di0.set 0 rootBv) (ds0.set 0 0#64) pw0 m0 :=
      ⟨by simp [hdi0L], by simp [hds0L], hpw0L, sep_dfs_arr3_back hm0b⟩
    fsteps_straight; refine wp_loop_inv (ts := [i64, i64, i64])
      (fun x ml => BbDfsLoopPred d in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
        wl.factOff remScr treeBase nNodesN rootIdxN ws.fact premTerms s.header.concl Fbb
        x.1.toNat x.2.1.toNat ml)
      (fun x _ => x.2.2.1.toNat)
      (fun _ hJd => by
        fsteps_straight
        have h0i : ((di0.set 0 rootBv).getD 0 0#64).toNat = rootIdxN := by
          rw [cpc_getD_set_eq (hdi0L.symm ▸ by decide)]; exact hriBvN
        have h0s : ((ds0.set 0 0#64).getD 0 0#64).toNat = 0 := by
          rw [cpc_getD_set_eq (hds0L.symm ▸ by decide)]; rfl
        exact hJd (1#64, 0#64, _, ()) m0 ⟨_, _, _, hm0, bbSynDfsInv_init hriLt h0i h0s⟩)
      (fun _ x ml hx ihD => ?_)
    rcases x with ⟨spBv, depBv, budBv, ⟨⟩⟩; dsimp only [BbDfsLoopPred] at hx
    rcases hx with ⟨di, ds, pw, hmL, hInv⟩; (try dsimp only [Blocks.get])
    have herr0L : Q (0#64, ()) ml := herr0 ml (hUnCarv di ds pw ml hmL)
    refine wp_join0_same (spBv = 0#64 ∨ budBv = 0#64)
      (fun _ _ => by
        (try dsimp only [Blocks.get]); rw [← hkBbExit]
        fsteps_straight; refine wp_join_same (ts := [i64])
          (fun y => (y.1 = 0#64 ∨ y.1 = 1#64) ∧ (y.1 = 1#64 → spBv = 0#64))
          (fun _ y hy => by
            rcases y with ⟨retV, ⟨⟩⟩; dsimp only at hy; rcases hy with ⟨hr01, hrImp⟩
            (try dsimp only [Blocks.get]); fsteps_straight
            refine hQ retV ml hr01 (hUnCarv di ds pw ml hmL) fun hr1 => ?_
            have hsp0 : spBv.toNat = 0 := by rw [hrImp hr1]; rfl
            exact ⟨hopcOk, hflOk, (hInv.2.2.2.1 hsp0).2⟩)
          (fun _ hJRet => by
            refine wp_jnz_split' (fun hsp0B => ?_) (fun _ => ?_)
            · fsteps_straight; exact hJRet (1#64, ()) ⟨Or.inr rfl, fun _ => of_decide_eq_true hsp0B⟩
            · fsteps_straight; exact hJRet (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩))
      (fun _ hJExit => ?_)
    fsteps_straight; refine wp_jnz_split' (fun hspPosB => ?_) (fun hsp0B => by
      fsteps_straight; apply hJExit; left
      exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp (cpc_bv_ult_false hsp0B)))
    fsteps_straight; refine wp_jnz_split' (fun hbudPosB => ?_) (fun hbud0B => by
      fsteps_straight; apply hJExit; right
      exact BitVec.eq_of_toNat_eq (Nat.le_zero.mp (cpc_bv_ult_false hbud0B)))
    have hspPos : 0 < spBv.toNat := cpc_bv_ult_true hspPosB
    have hbudPos : 0 < budBv.toNat := cpc_bv_ult_true hbudPosB
    have hspLe : spBv.toNat ≤ 32 := hInv.1; have hdepLe : depBv.toNat ≤ 32 := hInv.2.1
    have hsp1Lt32 : spBv.toNat - 1 < 32 := Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (by decide)) hspLe
    have hdiL := hmL.1; have hdsL := hmL.2.1; have hpwL := hmL.2.2.1
    have hbudSub : (budBv - (1 : BitVec 64)).toNat < budBv.toNat := by
      rw [cpc_bv64_sub1_toNat hbudPos]; exact Nat.sub_lt hbudPos (by decide)
    have hsp1Off : ((spBv - (1 : BitVec 64)) * (8 : BitVec 64)) =
        BitVec.ofNat 64 (8 * (spBv.toNat - 1)) := by
      have hs1 := cpc_bv64_sub1_toNat hspPos
      rw [bb_bv64_mul8_ofNat (hs1.symm ▸ Nat.lt_trans hsp1Lt32 (by decide)), hs1]
    have hmArrL := sep_dfs_arr3 hmL.2.2.2
    fsteps_straight; refine wp_load_arr64_at (by fperm hmArrL) (idx := spBv.toNat - 1)
      (hdiL.symm ▸ hsp1Lt32) (by dsimp only [Arg.val]; rw [hsp1Off]) ?_
    fsteps_straight; refine wp_load_arr64_at (by fperm hmArrL) (idx := spBv.toNat - 1)
      (hdsL.symm ▸ hsp1Lt32) (by dsimp only [Arg.val]; exact congrArg (_ + ·) hsp1Off) ?_
    let idxBv := di.getD (spBv.toNat - 1) 0#64; let phaseBv := ds.getD (spBv.toNat - 1) 0#64
    have hidxLt : idxBv.toNat < nNodesN :=
      ((hInv.2.2.2.2 hspPos).2.1 (spBv.toNat - 1) (Nat.sub_lt hspPos (by decide))).1
    have hnptrEq : (certPtr + BitVec.ofNat 64 c.header.layout.auxOff +
        BitVec.setWidth 64 (BitVec.ofNat 32 treeOffN)) + (idxBv * (24 : BitVec 64)) =
        certPtr + BitVec.ofNat 64 (auxOff + treeOffN + 24 * idxBv.toNat) := by
      have h24Lt : idxBv.toNat * 24 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 24 (Nat.le_trans (Nat.le_of_lt hidxLt) hnnMax))
          (by decide)
      rw [htreePtrEq, show idxBv * (24 : BitVec 64) = BitVec.ofNat 64 (24 * idxBv.toNat) from
        BitVec.eq_of_toNat_eq (by
          rw [bb_bv64_mul_small h24Lt, BitVec.toNat_ofNat, Nat.mul_comm 24,
            Nat.mod_eq_of_lt h24Lt]; rfl)]
      exact ptr_add_ofNat_assoc certPtr treeBase (24 * idxBv.toNat)
    obtain ⟨RcertL, hmCertL⟩ : ∃ R, (bytes certPtr cert ⋆ R) ml := by fperm hmL.2.2.2
    have rdT : ∀ (offN : Nat) {a0 a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]},
        a0.val = certPtr + BitVec.ofNat 64 (auxOff + treeOffN + 24 * idxBv.toNat) →
        a1.val.toNat = offN → offN ≤ 20 →
        wp Γ Q X (k (auxRd32 cert (treeBase + 24 * idxBv.toNat + offN), ())) ml →
        wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (a0, a1, ()) k) ml :=
      fun offN {_ _ _} ha0 ha1 hle hk => wp_bb_rd_tree32 hAuxRd32 ha0 (offN := offN) ha1
        hcertFit hidxLt htreeEndCert hle hmCertL hk
    fsteps_straight; refine rdT 0 hnptrEq rfl (by decide) ?_
    rw [Nat.add_zero]; generalize htagDef : auxRd32 cert (treeBase + 24 * idxBv.toNat) = tagBv
    fsteps_straight; refine LeanQbe.T.wp_join_group
      (fun y ml' => BbDfsLoopPred d in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
        wl.factOff remScr treeBase nNodesN rootIdxN ws.fact premTerms s.header.concl Fbb
        y.1.toNat y.2.1.toNat ml')
      (fun _ y ml' hP => by
        rcases y with ⟨sp', dep', ⟨⟩⟩; (try dsimp only [Blocks.get]); fsteps_straight
        exact ihD (sp', dep', budBv - (1 : BitVec 64), ()) ml' hbudSub hP)
      (fun Js hJs => ?_)
    refine wp_jnz_split' (fun htag0B => ?_) (fun htagNe0B => ?_)
    · rw [← hkBbTag0]
      have htag0 : auxRd32 cert (treeBase + 24 * idxBv.toNat) = 0#64 :=
        htagDef.trans (of_decide_eq_true htag0B)
      have hdepSp1 : depBv.toNat = spBv.toNat - 1 := by
        rcases (hInv.2.2.2.2 hspPos).2.2.2 with ⟨_, hd⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, hne, _⟩
        · exact hd
        · exact absurd htag0 hne
        · exact absurd htag0 hne
      have hmLeaf := sep_dfs_leaf hmL.2.2.2
      have hscrLe : wl.scratchOff ≤ workLen.toNat :=
        Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header
          htotN32).2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
      have hscrSum : wl.scratchOff + remScr = workLen.toNat := Nat.add_sub_of_le hscrLe
      have hbaseWN : (workPtr + BitVec.ofNat 64 wl.scratchOff).toNat =
          workPtr.toNat + wl.scratchOff := by
        rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hscrLe workLen.isLt),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hscrLe _) hworkFit)]
      have hbase1280 : workPtr.toNat + wl.scratchOff + 1280 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (by decide : 1280 ≤ 2048) hremGe2048)
          _) (by rw [Nat.add_assoc, hscrSum]; exact hworkFit)
      have hbaseK : ∀ (k : Nat) (kv : Val i64), kv.toNat = k → k ≤ 1280 →
          (workPtr + BitVec.ofNat 64 wl.scratchOff + kv).toNat =
            workPtr.toNat + wl.scratchOff + k := fun k kv hkv hk => by
        rw [BitVec.toNat_add, hbaseWN, hkv, Nat.mod_eq_of_lt
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hbase1280)]
      have hp512N := hbaseK 512 512 rfl (by decide)
      have hp1280N := hbaseK 1280 1280 rfl (by decide)
      have hnodeEnd24 : treeBase + 24 * idxBv.toNat + 24 ≤ cert.length := by
        rw [Nat.add_assoc, show 24 * idxBv.toNat + 24 = 24 * (idxBv.toNat + 1) from
          (Nat.mul_succ 24 _).symm]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hidxLt))
          _) htreeEndCert
      fsteps_straight; c0_hcall hLeaf
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen,
        in0, cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos,
        ws, s, premTerms, treeBase + 24 * idxBv.toNat, pw, bbPath pw depBv.toNat,
        remScr - 1280, array (t := i64) baseW di ⋆ array (t := i64) (baseW + 256#64) ds ⋆ Fbb,
        hstepPtr, hact, hnptrEq, hnodeEnd24, hdepLe, hpwL,
        by rw [hp512N, hp1280N, Nat.add_assoc]; exact Nat.le_refl _,
        by rw [hp1280N]; exact Nat.le_add_right _ _,
        by rw [hp1280N, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_trans (by decide) hremGe2048),
               Nat.add_assoc, hscrSum], rfl, hInv.2.2.1, hmLeaf,
        fun rL mlL hrL01 hmL' hrLOk => ?_⟩
      have hmL'' : BbDfsLoopMem in0Ptr certPtr workPtr baseW in0 cert ws.state.toBytes
          wl.factOff remScr ws.fact Fbb di ds pw mlL := ⟨hdiL, hdsL, hpwL, sep_dfs_leaf_back hmL'⟩
      have herr0Ll : Q (0#64, ()) mlL := herr0 mlL (hUnCarv di ds pw mlL hmL'')
      fguard_ok herr0Ll => hrLNe0; fsteps_straight
      have hleafOk := hrLOk (hrL01.resolve_left hrLNe0); rw [hdepSp1] at hleafOk
      have hspSubN : (spBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 := cpc_bv64_sub1_toNat hspPos
      refine hJs (spBv - (1 : BitVec 64), depBv, ()) mlL ⟨di, ds, pw, hmL'', ?_⟩
      rw [hspSubN, hdepSp1]; exact bbSynDfsInv_pop hInv hspPos (Nat.le_of_eq hdepSp1.symm) hleafOk
    · rw [← hkBbTagNe0]
      have htagNe : auxRd32 cert (treeBase + 24 * idxBv.toNat) ≠ 0#64 :=
        htagDef ▸ of_decide_eq_false htagNe0B
      fsteps_straight; refine rdT 4 hnptrEq rfl (by decide) ?_
      fsteps_straight; refine rdT 8 hnptrEq rfl (by decide) ?_
      fsteps_straight; refine rdT 12 hnptrEq rfl (by decide) ?_
      fsteps_straight; refine rdT 16 hnptrEq rfl (by decide) ?_
      fsteps_straight; refine rdT 20 hnptrEq rfl (by decide) ?_
      generalize hvtDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 4) = varTidBv
      generalize hflDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 8) = flitBv
      generalize hsgnDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 12) = sgnBv
      generalize hlidxDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 16) = lidxBv
      generalize hridxDef : auxRd32 cert (treeBase + 24 * idxBv.toNat + 20) = ridxBv
      obtain ⟨RstL, hmStL⟩ : ∃ R, (bytes workPtr ws.state.toBytes ⋆ R) ml := by fperm hmL.2.2.2
      fguard_ok herr0L => hlidxLt; fguard_ok herr0L => hridxLt
      frecipe bb_st hmStL; rw [hstTotN]; fguard_ok herr0L => hvtLtB
      have hvtLt : varTidBv.toNat < totNodes := by
        rwa [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32] at hvtLtB
      have hvt32N : (BitVec.setWidth 32 varTidBv).toNat = varTidBv.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hvtLt htotN32)]
      have hvtBnd : (BitVec.setWidth 32 varTidBv).toNat < rawNodeBound true in0 cert := by
        unfold rawNodeBound; simp only [↓reduceIte, ← hpHdr, ← hcHdr, hvt32N]; exact hvtLt
      obtain ⟨RbufsL, hmBufsL⟩ := sep_dfs_bufs rfl rfl hmL.2.2.2
      fsteps_straight; c0_hcall hNodeSp
      refine ⟨true, in0, cert, RbufsL, hctx.1, hvtBnd,
        by rw [hvt32N]; exact (hnodeInt _ hvtLt).1, hmBufsL, ?_⟩
      rw [hvt32N]; fguard_ok herr0L => hspIntB
      have hvtInt : d.nodeSortExt varTidBv.toNat = .int := (hnodeInt _ hvtLt).2 hspIntB
      fguard_ok herr0L => hflLtB; fguard_ok herr0L
      have hflLt : flitBv.toNat < p.header.nLit.toNat + c.header.nLitX.toNat := by
        rwa [htotLitsN] at hflLtB
      obtain ⟨Rin0L, hmIn0L⟩ : ∃ R, (bytes in0Ptr in0 ⋆ R) ml := by fperm hmL.2.2.2
      fsteps_straight; refine wp_join_same (ts := [i64])
        (fun y => y.1 = if flitBv.toNat < p.header.nLit.toNat then
            u64AtByteOff in0 p.header.layout.litOff flitBv.toNat
          else u64AtByteOff cert c.header.layout.litXOff (flitBv.toNat - p.header.nLit.toNat))
        (fun _ y hmagEq => ?_) (fun _ hJMag => ?_)
      · rcases y with ⟨magBv, ⟨⟩⟩; dsimp only at hmagEq; (try dsimp only [Blocks.get])
        fguard_ok herr0L => hmagLt
        fsteps_straight; refine wp_join_same (ts := [i64])
          (fun z => z.1 = if sgnBv = 0#64 then magBv else -magBv)
          (fun _ z hkvalEq => ?_)
          (fun _ hJKv => by
            refine wp_jnz_split' (fun hs0B => ?_) (fun hsNe0B => ?_)
            · fsteps_straight; apply hJKv; dsimp only
              have hs0 : sgnBv = 0#64 := of_decide_eq_true hs0B; simp only [hs0, ↓reduceIte]
            · fsteps_straight; apply hJKv; dsimp only
              have hsNe : sgnBv ≠ 0#64 := of_decide_eq_false hsNe0B; simp only [hsNe, ↓reduceIte])
        rcases z with ⟨kval, ⟨⟩⟩; dsimp only at hkvalEq; (try dsimp only [Blocks.get])
        rcases bb_kval_props hmagLt (by rw [hflDef]; exact hmagEq) hsgnDef.symm hkvalEq
          with ⟨hkv0Eq, hkv1Eq⟩
        have hvtNodeEq : varTidBv.toNat = bbNodeVarTid cert treeBase idxBv.toNat := by
          unfold bbNodeVarTid; rw [hvtDef]
        fsteps_straight; refine LeanQbe.T.wp_join_group (fun y m1 => Js y m1)
          (fun _ y m1 h1 => by (try dsimp only [Blocks.get]); fsteps_straight; exact h1)
          (fun Js1 hJs1 => ?_)
        refine wp_jnz_split' (fun hph0B => ?_) (fun hphNe0B => ?_)
        · have hph0 : phaseBv.toNat = 0 := by
            have h1 : phaseBv = 0#64 := of_decide_eq_true hph0B; rw [h1]; rfl
          fguard_ok herr0L => hspLt32; fguard_ok herr0L => hdepLt32
          refine bb_slot_mul8_eqs baseW spBv depBv hspPos hspLt32 hdepLt32
            fun hpSt1 hpDiS hpDsS hpPw0 hpPw1 hpPw2 => ?_
          frecipe bb_push6 (1#64) (depBv.toNat) hdepLt32 kval (0#64) lidxBv
          fsteps_straight; apply hJs1; apply hJs
          have hsp1N : (spBv + (1 : Val i64)).toNat = spBv.toNat + 1 :=
            cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ hspLt32) (by decide))
          have hdep1N : (depBv + (1 : Val i64)).toNat = depBv.toNat + 1 :=
            cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ hdepLt32) (by decide))
          refine ⟨_, _, _, ⟨by simp [hdiL], by simp [hdsL], by simp [hpwL],
            sep_dfs_arr3_back hm6⟩, ?_⟩
          rw [hsp1N, hdep1N]
          exact bbSynDfsInv_push_left hInv hspPos hspLt32 hdiL hdsL hpwL hph0 htagNe
            hvtNodeEq hkv0Eq (Nat.lt_trans hlidxLt hidxLt) (hdNodesEq.symm ▸ hvtLt) hvtInt
        · fsteps_straight; refine LeanQbe.T.wp_join_group (fun y m1 => Js1 y m1)
            (fun _ y m1 h1 => by (try dsimp only [Blocks.get]); fsteps_straight; exact h1)
            (fun Js2 hJs2 => ?_)
          refine wp_jnz_split' (fun hph1B => ?_) (fun hphNe1B => ?_)
          · have hph1 : phaseBv.toNat = 1 := by
              have h1 : phaseBv = 1#64 := of_decide_eq_true hph1B; rw [h1]; rfl
            fguard_ok herr0L => hspLt32; fguard_ok herr0L => hdepNzB
            have hdepPos : 0 < depBv.toNat := bb_pos_of_ne0 hdepNzB
            have hd1N : (depBv - (1 : Val i64)).toNat = depBv.toNat - 1 :=
              cpc_bv64_sub1_toNat hdepPos
            have hdm1Lt : depBv.toNat - 1 < 32 :=
              Nat.lt_of_lt_of_le (Nat.sub_lt hdepPos (by decide)) hdepLe
            refine bb_slot_mul8_eqs baseW spBv (depBv - (1 : Val i64)) hspPos hspLt32
              (hd1N.symm ▸ hdm1Lt) fun hpSt1 hpDiS hpDsS hpPw0 hpPw1 hpPw2 => ?_
            rw [hd1N] at hpPw0 hpPw1 hpPw2
            frecipe bb_push6 (2#64) (depBv.toNat - 1) hdm1Lt (kval + (1 : BitVec 64)) (1#64) ridxBv
            fsteps_straight; apply hJs2; apply hJs1; apply hJs
            have hsp1N : (spBv + (1 : Val i64)).toNat = spBv.toNat + 1 :=
              cpc_bv64_succ_toNat (Nat.lt_trans (Nat.succ_lt_succ hspLt32) (by decide))
            refine ⟨_, _, _, ⟨by simp [hdiL], by simp [hdsL], by simp [hpwL],
              sep_dfs_arr3_back hm6⟩, ?_⟩
            rw [hsp1N]; exact bbSynDfsInv_push_right hInv hspPos hspLt32 hdiL hdsL hpwL hph1 htagNe
              hvtNodeEq hkv1Eq (Nat.lt_trans hridxLt hidxLt) (hdNodesEq.symm ▸ hvtLt) hvtInt
          · fguard_ok herr0L; fsteps_straight
            have hphNe0 : phaseBv.toNat ≠ 0 := fun hz =>
              (of_decide_eq_false hphNe0B) (BitVec.eq_of_toNat_eq hz)
            have hphNe1 : phaseBv.toNat ≠ 1 := fun h1 =>
              (of_decide_eq_false hphNe1B) (BitVec.eq_of_toNat_eq h1)
            have ⟨hdepSp, htopOk⟩ : depBv.toNat = spBv.toNat ∧
                RawBbSubtreeOk d premTerms s.header.concl (bbPath pw (spBv.toNat - 1)) := by
              rcases (hInv.2.2.2.2 hspPos).2.2.2 with ⟨h0, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, hd, _, hok⟩
              · exact absurd h0 hphNe0
              · exact absurd h1 hphNe1
              · exact ⟨hd, hok⟩
            have hspSubN : (spBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 :=
              cpc_bv64_sub1_toNat hspPos
            have hdepSubN : (depBv - (1 : BitVec 64)).toNat = spBv.toNat - 1 := by
              rw [cpc_bv64_sub1_toNat (hdepSp.symm ▸ hspPos), hdepSp]
            apply hJs2; apply hJs1; apply hJs; refine ⟨di, ds, pw, hmL, ?_⟩
            rw [hspSubN, hdepSubN]
            exact bbSynDfsInv_pop hInv hspPos (hdepSp.symm ▸ Nat.sub_le _ 1) htopOk
      · have hmPhL := bytes_focus_probHdr hpf.1 hin0Le64 hmIn0L
        frecipe bb_ph ph hmPhL; fsteps_straight
        refine wp_jnz_split' (fun hflPB => ?_) (fun hflCB => ?_)
        · have hflP : flitBv.toNat < p.header.nLit.toNat := by
            have h1 := cpc_bv_ult_true hflPB; rwa [hphNLit] at h1
          fsteps_straight; refine wp_call_rd_u64 hRd64 hpLitEq (qN := flitBv.toNat) rfl hin0Fit
            (bb_mul8_add8_le hpLitEnd hflP) hmIn0L ?_
          fsteps_straight; exact hJMag _ (by simp [hflP])
        · have hflC : p.header.nLit.toNat ≤ flitBv.toNat := by
            have h1 := cpc_bv_ult_false hflCB; rwa [hphNLit] at h1
          have hsubFl : (flitBv - BitVec.setWidth 64 ph.n_lit).toNat =
              flitBv.toNat - p.header.nLit.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hphNLit]; exact hflC)), hphNLit]
          have hsubLt : flitBv.toNat - p.header.nLit.toNat < c.header.nLitX.toNat :=
            Nat.sub_lt_left_of_lt_add hflC hflLt
          frecipe bb_ph ph hmPhL; fsteps_straight
          refine wp_call_rd_u64 hRd64 hcLitEq hsubFl hcertFit (bb_mul8_add8_le hcLitEnd hsubLt)
            hmCertL ?_
          fsteps_straight; exact hJMag _ (by simp [Nat.not_lt.mpr hflC])
/-! ## 6. Compile-Time `#assert_std3` Kernel Axiom Audits -/
#assert_std3 cpc_match_bb_path_bound_cap_wp
#assert_std3 cpc_match_bb_path_bound_wp
#assert_std3 cpc_check_bb_leaf_wp
#assert_std3 cpc_check_sub_lia_bb_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
