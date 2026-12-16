/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LratParse
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
/-!
# Shared LRAT (`StepOp.subLrat` `0x0083`) Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.Lrat`)
Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for all 7 LRAT C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`:
Re-exports `Sub.LratParse`; verifies `cpc_lrat_formula_entails_cl_wp` & `cpc_check_sub_lrat_wp`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit
/-! ## 5. `cpc_lrat_formula_entails_cl_wp` -/
private theorem u16_eq_of_bv32_ofNat {u want : UInt16} {v : BitVec 32} (h : BitVec.ofNat 32 u.toNat
    = v) (hw : v.toNat = want.toNat) : u = want :=
  cpc_u16_eq_of_bv32 (h.trans (BitVec.eq_of_toNat_eq (by
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans want.toNat_lt (by decide))])))
private theorem arity_eq_of_bv32_ofNat {ar want : ArityCode} {v : BitVec 32} (h : BitVec.ofNat 32
    ar.toUInt16.toNat = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want :=
  cpc_arity_eq_of_bv32 (by rw [u16_eq_of_bv32_ofNat h hw])
private theorem lrat_u32_add_lt64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + b < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add ha hb) (by decide)
private theorem lrat_bv64_succ {x : BitVec 64} {n : Nat} (h : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) hn)
private theorem lrat_len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)
private theorem lrat_bv32_succ_le {x : BitVec 32} {n : Nat} (h : x.toNat ≤ n)
    (hn : n + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ h) hn)]
private theorem lrat_lt_of_lt_succ_ne {i n : Nat} (h1 : i < n + 1) (h2 : i ≠ n) : i < n :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2
private theorem lrat_dim_lt32 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 32 :=
  Nat.lt_trans h (by unfold dimacsBound; decide)
private theorem lrat_dim_lt64 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans (lrat_dim_lt32 h) (by decide)
private theorem lrat_dim_s_lt64 {n : Nat} (h : n < dimacsBound) : n + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (by unfold dimacsBound; decide)
private theorem lrat_sub_mod64 {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (2 ^ 64 - a + b) % 2 ^ 64 = b - a := by
  have h1 : 2 ^ 64 - a + b = 2 ^ 64 + (b - a) := by
    conv => lhs; rw [← Nat.add_sub_of_le hle]
    rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_le_of_lt hle hb))]
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb)]
private theorem lrat_mv_le_2div2 (mv : Nat) : mv + 1 ≤ 2 * ((mv + 2) / 2) := by
  refine Nat.le_of_add_le_add_right (b := 1) ?_
  rw [Nat.add_assoc]; conv => lhs; rw [← Nat.div_add_mod (mv + 2) 2]
  exact Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) _
private theorem lrat_sub_eq_succ {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem lrat_lm_bnds {auxOff lmOff i nLits auxB clen : Nat} (hi : i < nLits)
    (hlm : lmOff + 8 * nLits ≤ auxB) (ha : auxOff + auxB ≤ clen) :
    auxOff + lmOff + 8 * i + 4 ≤ clen ∧ auxOff + lmOff + (8 * i + 4) + 4 ≤ clen ∧
    lmOff + 8 * i + 4 ≤ auxB ∧ lmOff + 8 * i + 4 + 4 ≤ auxB := by
  have h8 : lmOff + 8 * i + 8 ≤ auxB := by
    have h1 : lmOff + 8 * i + 8 = lmOff + 8 * (i + 1) := by rw [Nat.add_assoc, ← Nat.mul_succ]
    exact h1 ▸ Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) _) hlm
  have h4 : lmOff + 8 * i + 4 ≤ auxB := Nat.le_trans (Nat.add_le_add_left (by decide) _) h8
  have h44 : lmOff + 8 * i + 4 + 4 ≤ auxB := (Nat.add_assoc _ 4 4).symm ▸ h8
  have hc8 : auxOff + lmOff + (8 * i + 4) + 4 ≤ clen := by
    have heq : auxOff + lmOff + (8 * i + 4) + 4 = auxOff + (lmOff + 8 * i + 8) := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc (lmOff)]
    exact heq ▸ Nat.le_trans (Nat.add_le_add_left h8 _) ha
  have hc4 : auxOff + lmOff + 8 * i + 4 ≤ clen :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ 4) _) 4) hc8
  exact ⟨hc4, hc8, h4, h44⟩
private theorem lrat_step_bnds {stepOff pos nPrem nArg stepW clen : Nat}
    (h4 : stepOff % 4 = 0) (hsB : stepOff + 4 * stepW ≤ clen)
    (hn : pos + 4 + nPrem + nArg ≤ stepW) (hsW32 : stepW < 2 ^ 32) :
    stepOff + 4 * pos + 16 ≤ clen ∧ stepOff + 4 * pos = 4 * (stepOff / 4 + pos) ∧
    stepOff + 4 * (pos + 4 + nPrem + nArg) ≤ clen ∧
    stepOff + 4 * (pos + 4 + nPrem) ≤ clen ∧ nPrem + 1 < 2 ^ 32 := by
  have hfull : stepOff + 4 * (pos + 4 + nPrem + nArg) ≤ clen :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hn) _) hsB
  have hprem : stepOff + 4 * (pos + 4 + nPrem) ≤ clen :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) _) hfull
  have h16 : stepOff + 4 * pos + 16 ≤ clen := by
    have heq : stepOff + 4 * pos + 16 = stepOff + 4 * (pos + 4) := by
      rw [Nat.mul_add, Nat.add_assoc]
    rw [heq]; exact Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)) _) hprem
  have hmul : stepOff + 4 * pos = 4 * (stepOff / 4 + pos) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]
  have h1 : nPrem + 1 ≤ 4 + nPrem := by
    rw [Nat.add_comm 4 nPrem]; exact Nat.add_le_add_left (by decide : 1 ≤ 4) nPrem
  have h2 : 4 + nPrem ≤ pos + 4 + nPrem := Nat.add_le_add_right (Nat.le_add_left 4 pos) nPrem
  have hnp1 : nPrem + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_trans (Nat.le_add_right _ nArg) hn)) hsW32
  exact ⟨h16, hmul, hfull, hprem, hnp1⟩
private theorem lrat_pool_idx_add (a0 : UInt32) (kBv : BitVec 32) :
    (BitVec.setWidth 64 a0.toBitVec + BitVec.setWidth 64 kBv).toNat = a0.toNat + kBv.toNat := by
  have hb64 : (BitVec.setWidth 64 a0.toBitVec).toNat + (BitVec.setWidth 64 kBv).toNat < 2 ^ 64 := by
    rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact lrat_u32_add_lt64 a0.toNat_lt kBv.isLt
  rw [bv64_add_toNat hb64, bv32_setWidth64_toNat, bv32_setWidth64_toNat]; rfl
private theorem lrat_1ne0 : (1#32 : BitVec 32) ≠ 0#32 := by decide
private theorem lrat_0ne1 : (0#32 : BitVec 32) ≠ 1#32 := by decide
private theorem lrat_getD_eq {α : Type} {ws : List α} {dflt : α} {i : Nat} (hi : i < ws.length) :
    ws.getD i dflt = ws[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
private theorem lrat_getD_set_mem {α : Type} {ws : List α} {k u : Nat} (hk : k < ws.length)
    (v dflt : α) (hv : v = dflt) (hp : u ≠ k → ws.getD u dflt = dflt) :
    (ws.set k v).getD u dflt = dflt := by
  by_cases h : u = k
  · subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hk, hv]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h),
      ← List.getD_eq_getElem?_getD]; exact hp h
private theorem lrat_bv32_mul4 (x : BitVec 32) :
    BitVec.setWidth 64 x * 4#64 = BitVec.ofNat 64 (4 * x.toNat) := by
  have h4x : 4 * x.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
  have hm : 4 * (BitVec.setWidth 64 x).toNat < 2 ^ 64 := by rw [bv32_setWidth64_toNat]; exact h4x
  apply BitVec.eq_of_toNat_eq
  rw [bv64_mul4_toNat_of_lt hm, bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt h4x]
private theorem lrat_pool_child_lt {d : DagView} {tid : Nat} {nr : NodeRec} {op0 : UInt16}
    {P Q : Prop} (hcases : (nr.op = op0 ∧ P) ∨ (nr.op ≠ op0 ∧ Q ∧ ∀ j < nr.a1.toNat,
      ∀ h : nr.a0.toNat + j < (d.poolForNode tid).size,
        ((d.poolForNode tid)[nr.a0.toNat + j]'h).toNat < tid))
    (hop : nr.op ≠ op0) :
    ∀ j < nr.a1.toNat, ∀ h : nr.a0.toNat + j < (d.poolForNode tid).size,
      ((d.poolForNode tid)[nr.a0.toNat + j]'h).toNat < tid := by
  rcases hcases with ⟨hdt, _⟩ | ⟨_, _, hch⟩
  · exact absurd hdt hop
  · exact hch
private theorem lrat_ptr_mul (p x : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    p + x * BitVec.ofNat 64 k = p + BitVec.ofNat 64 (k * x.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_ofNat_toNat_of_lt hk, BitVec.toNat_ofNat, Nat.mul_comm]
private theorem lrat_bud_sub1 {bud : BitVec 64} (h : 0 < bud.toNat) :
    (bud - 1#64).toNat < bud.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ bud.toNat from h))]
  exact Nat.sub_lt h (by decide)
local fc_recipe! lrat_ret0 (herr h) := "
  c0_hsplit_nobound
  · c0fg; exact $herr
  revert hc; intro $h"
local fc_recipe! lrat_ret0_r (herr h) := "
  c0_hsplit_nobound; rotate_left
  · c0fg; exact $herr
  revert hc; intro $h"
private theorem wp_ld_st0_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p w : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m) (ha : a.val = p)
    (heq : st.in0_ptr = w) (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_state_0 hm ha (heq ▸ hk)
private theorem wp_ld_st64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p v w : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 8 ≤ 128)
    (hsl : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_state_u64 off hm ha ho hsl (heq ▸ hk)
private theorem wp_ld_st32_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {v w : BitVec 32} {st : CpcState} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 128)
    (hsl : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (heq : v = w)
    (hk : wp Γ Q X (k w) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_state_u32 off hm ha ho hsl (heq ▸ hk)
private theorem wp_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk
private theorem wp_ld_sh_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk
private theorem lrat_opAr_of_eq {raw : CpcNodeRec} {nr : NodeRec}
    (hopEq : (raw.op_ar &&& 65535#32) = BitVec.ofNat 32 nr.op.toNat)
    (harEq : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    {k : BitVec 32} (hEq : raw.op_ar = k) (opW : NodeOp) (arW : ArityCode)
    (hk : k = BitVec.ofNat 32 (opW.toUInt16.toNat + 65536 * arW.toUInt16.toNat) := by
      dsimp [NodeOp.toUInt16, ArityCode.toUInt16]) :
    nr.op = opW.toUInt16 ∧ nr.ar = arW :=
  lrat_opAr_decode_of_raw (opW := opW) (arW := arW) hopEq harEq (hk ▸ hEq)
public theorem cpc_lrat_formula_entails_cl_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base"
    cpcNodePoolBaseSpec) (hLit : Γ.Has "cpc_lrat_lit_in_clause" cpcLratLitInClauseSpec) : ∀ xs m Q
    X, cpcLratFormulaEntailsClSpec xs m Q X → Func.wp Γ cpc_lrat_formula_entails_cl_body xs m Q X
    := by
  rintro ⟨workPtr, lmPtr, infoPtr, tidBv, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, st, lmOff, litMap, clBuf, nCl, nLits, clWs, F,
     hctx, hstEq, htidLt, hlmPtr, hlmBnd, hdecLm, hLmValid, hnClLe, hclFit, hinfoFit, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let lits := (clWs.take nCl.toNat).map decodeLratClCode
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _, _, _, _, _, _, _, _⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have hmSt : (bytes workPtr st.toBytes ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ array (t := i64)
    infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := by fperm hm
  have hmInfo : (array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr
      cert ⋆ bytes workPtr st.toBytes ⋆ array (t := i64) clBuf clWs ⋆ F)) m :=
    (by fperm hm)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (bytes workPtr st.toBytes ⋆ array (t :=
      i64) infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ F)) m :=
    (by fperm hm)
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ (bytes workPtr st.toBytes ⋆ array (t :=
      i64) infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := hmDag
  have hstIn0 : st.in0_ptr = in0Ptr := (by rw [hstEq]; rfl)
  have hstCert : st.cert_ptr = certPtr := (by rw [hstEq]; rfl)
  have hstTotN : st.total_nodes = BitVec.ofNat 32 d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState, DagView.nNodes]; rw [hnP, hnC]
  have callLit : ∀ {t : BitVec 32} (ht : t.toNat < d.nNodes) {k : Tup Val [i64] → Expr Val Cont
      [i64]}, (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → DagLitInDimacsClause d litMap
      lits t.toNat) → wp Γ Q X (k (r, ())) m) → wp Γ Q X (Expr.call (as := [i64, i64, i64, i64,
      i32]) (bs := [i64]) "cpc_lrat_lit_in_clause" (Arg.var workPtr, Arg.var lmPtr, Arg.var nLits,
      Arg.var infoPtr, Arg.var t, ()) k) m := by
    intro t ht k hk; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
    exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, lmOff, litMap, clBuf, nCl, nLits, clWs, F,
      hctx, hstEq, ht, hlmPtr, hlmBnd, hdecLm, hLmValid, hnClLe, hclFit, hinfoFit, hm, hk⟩
  unfold Func.wp cpc_lrat_formula_entails_cl_body
  refine wp_ld_st0_eq hmSt rfl hstIn0 ?_; c0fg
  refine wp_ld_st64_eq 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr hstCert ?_; c0fg
  refine lrat_wp_load_array_u64 infoPtr 2 (by simp) hmInfo (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; c0fg
  refine callLit htidLt fun r0 _ hr0Ok => ?_; c0_hsplit_nobound
  · c0fg; exact hQ 1#64 (Or.inr rfl) fun _ => .lit htidLt (hr0Ok hc)
  · obtain ⟨nr, hnr⟩ := lrat_nodeRec?_some_of_lt htidLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, hnNodesLt, _, ha0Eq, ha1Eq, _, hopEq, harEq, _,
      _, _, hInl2B, hPoolB, _, _, _⟩
    c0fg; c0_hcall hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact htidLt, hmBufs, ?_⟩
    obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact htidLt) hmBufs
    let raw := rawNodeRec in0 cert tidBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tidBv.toNat) raw.toBytes ⋆ Rnode) m at hmNode
    dsimp only; c0fg; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
    c0fg; refine wp_ld_nr_opar hmNode (congrArg (_ + ·) rfl) ?_
    c0fg; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
      (fun _ _ m' hm' => by
        subst m'; dsimp only [Blocks.get]; refine wp_join_state (fun _ : Unit => ()) (fun _ m'' =>
          m'' = m) (fun _ _ m'' hm'' => by subst m''; exact hret0) (fun Jend hJend => ?_)
        c0_hsplit_nobound; rotate_left; · c0fg; exact hJend () m rfl
        have hopAnd : nr.op = NodeOp.and.toUInt16 := u16_eq_of_bv32_ofNat (hopEq.symm.trans hc) rfl
        c0_hsplit_nobound
        · have har2 : nr.ar = .inline2 :=
            arity_eq_of_bv32_ofNat (harEq.symm.trans hc) rfl
          have hchB : nr.a0.toNat < tidBv.toNat ∧ nr.a1.toNat < tidBv.toNat := by
            rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
            · rw [hopAnd] at hdt; exact absurd hdt (by decide)
            · exact ⟨h0, h1⟩
          have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hchB.1 htidLt
          have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans hchB.2 htidLt
          refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_)
          refine callLit (by simpa using ha0Lt) fun ra0 _ hra0Ok => ?_; c0_hsplit_nobound
          · c0fg; exact hQ 1#64 (Or.inr rfl) fun _ =>
              .andInline2Left htidLt hnr hopAnd har2 ha0Lt (hra0Ok hc)
          · c0fg; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
            refine callLit (by simpa using ha1Lt) fun ra1 hr01a1 hra1Ok => ?_
            c0fg; exact hQ ra1 hr01a1 fun hr1 =>
              .andInline2Right htidLt hnr hopAnd har2 ha1Lt (hra1Ok hr1)
        · c0fg; refine wp_join_state (fun _ : Unit => ()) (fun _ m3 => Jend () m3)
            (fun _ _ _ hJ => by try dsimp only [Blocks.get]; c0fg; exact hJ) (fun Jend2 hJend2 =>
            ?_)
          c0_hsplit_nobound; rotate_left; · c0fg; exact hJend2 () m (hJend () m rfl)
          have har3 : nr.ar = .pooled := arity_eq_of_bv32_ofNat (harEq.symm.trans hc) rfl
          rcases hPoolB har3 with ⟨hpoolFit, hpoolCases⟩
          change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tidBv.toNat).size at hpoolFit
          have hpoolCh : ∀ j < nr.a1.toNat, ∀ h : nr.a0.toNat + j < (d.poolForNode
              tidBv.toNat).size, ((d.poolForNode tidBv.toNat)[nr.a0.toNat + j]'h).toNat <
              tidBv.toNat := by refine lrat_pool_child_lt hpoolCases ?_; rw [hopAnd]; decide
          c0fg; c0_hcall hPool
          refine ⟨in0, cert, _, hdag, hmDag, ?_⟩
          dsimp only; c0fg; refine wp_loop_inv (ts := [i32])
            (fun p ml => ml = m ∧ p.1.toNat ≤ nr.a1.toNat)
            (fun p _ => nr.a1.toNat - p.1.toNat)
            (fun Jk hJk => by c0fg; exact hJk (0#32, ()) m ⟨rfl, Nat.zero_le _⟩)
            (fun Jk p ml hInvK ihK => ?_)
          rcases p with ⟨kBv, ⟨⟩⟩; rcases hInvK with ⟨hmlK, hkLe⟩
          subst ml; c0fg; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
          c0_hsplit_nobound; rotate_left; · c0fg; exact hJend2 () m (hJend () m rfl)
          have hkLt : kBv.toNat < nr.a1.toNat := hc
          refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_); c0fg
          have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode tidBv.toNat).size :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hpoolFit
          have hidxVal := lrat_pool_idx_add nr.a0 kBv
          refine lrat_wp_call_pool_elem hRd32 hctx htidLt hidxLt hmDag rfl hidxVal ?_
          let ck := (d.poolForNode tidBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
          have hckLt : ck.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) htidLt
          refine callLit (by simpa using hckLt) fun rck _ hrckOk => ?_; c0_hsplit_nobound
          · c0fg; exact hQ 1#64 (Or.inr rfl) fun _ => .andPooled htidLt hnr hopAnd har3 hkLt
              (Array.getElem?_eq_getElem hidxLt) hckLt (hrckOk hc)
          · c0fg; have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := by
              have h2 := nr.a1.toNat_lt; rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkLt h2)]
            exact ihK (kBv + 1#32, ()) m
              (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
              ⟨rfl, hk1 ▸ hkLt⟩)
      (fun JafterOr hJafterOr => ?_)
    c0_hsplit_nobound; rotate_left; · c0fg; exact hJafterOr () m rfl
    have hopOr : nr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32_ofNat (hopEq.symm.trans hc) rfl
    c0_hsplit_nobound
    · have har3 : nr.ar = .pooled := arity_eq_of_bv32_ofNat (harEq.symm.trans hc) rfl
      rcases hPoolB har3 with ⟨hpoolFit, hpoolCases⟩
      change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tidBv.toNat).size at hpoolFit
      have hpoolCh : ∀ j < nr.a1.toNat, ∀ h : nr.a0.toNat + j < (d.poolForNode tidBv.toNat).size,
          ((d.poolForNode tidBv.toNat)[nr.a0.toNat + j]'h).toNat < tidBv.toNat := by
        refine lrat_pool_child_lt hpoolCases ?_; rw [hopOr]; decide
      c0fg; c0_hcall hPool
      refine ⟨in0, cert, _, hdag, hmDag, ?_⟩
      dsimp only; c0fg; refine wp_loop_inv (ts := [i32])
        (fun p ml => ml = m ∧ p.1.toNat ≤ nr.a1.toNat ∧
          ∀ j < p.1.toNat, ∃ dk, (d.poolForNode tidBv.toNat)[nr.a0.toNat + j]? = some dk ∧
            dk.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dk.toNat)
        (fun p _ => nr.a1.toNat - p.1.toNat)
        (fun Jk hJk => by
          c0fg
          exact hJk (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
        (fun Jk p ml hInvK ihK => ?_)
      rcases p with ⟨kBv, ⟨⟩⟩; rcases hInvK with ⟨hmlK, hkLe, hall⟩
      subst ml; c0fg; refine wp_ld_nr_a1 hmNode (congrArg (_ + ·) rfl) (ha1Eq ▸ ?_)
      c0_hsplit_nobound
      · have hkLt : kBv.toNat < nr.a1.toNat := hc
        refine wp_ld_nr_a0 hmNode rfl (ha0Eq ▸ ?_); c0fg
        have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode tidBv.toNat).size :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hpoolFit
        have hidxVal := lrat_pool_idx_add nr.a0 kBv
        refine lrat_wp_call_pool_elem hRd32 hctx htidLt hidxLt hmDag rfl hidxVal ?_
        let dk := (d.poolForNode tidBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
        have hdkLt : dk.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) htidLt
        refine callLit (by simpa using hdkLt) fun rdk hr01dk hrdkOk => ?_
        frecipe lrat_ret0 hret0 hrdkNeB
        have hrdk1 : rdk = 1#64 := hr01dk.resolve_left hrdkNeB
        c0fg; have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := by
          have h2 := nr.a1.toNat_lt; rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkLt h2)]
        refine ihK (kBv + 1#32, ()) m
          (by dsimp only; rw [hk1]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
          ⟨rfl, hk1 ▸ hkLt, fun j hj => ?_⟩
        rw [hk1] at hj; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hall j hlt
        · exact ⟨dk, Array.getElem?_eq_getElem hidxLt, hdkLt, hrdkOk hrdk1⟩
      · c0fg; have hkGe : nr.a1.toNat ≤ kBv.toNat := Nat.le_of_not_lt hc
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          .orPooled htidLt hnr hopOr har3 fun k hk => hall k (Nat.lt_of_lt_of_le hk hkGe)
    · c0_hsplit_nobound
      rotate_left; · c0fg; exact hJafterOr () m rfl
      c0fg; refine wp_ld_st32_eq 108 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes
        hstTotN ?_
      c0fg; refine wp_loop_inv (ts := [i32, i64])
        (fun p ml => ml = m ∧ p.1.toNat < d.nNodes ∧
          (DagFormulaEntailsClause d litMap lits p.1.toNat →
            DagFormulaEntailsClause d litMap lits tidBv.toNat))
        (fun p _ => p.2.1.toNat)
        (fun Jc hJc => by c0fg; exact hJc (tidBv, _, ()) m ⟨rfl, htidLt, id⟩)
        (fun Jc p ml hInvC ihC => ?_)
      rcases p with ⟨curBv, budBv, ⟨⟩⟩; rcases hInvC with ⟨hmlC, hcurLt, hcurImp⟩
      subst ml; frecipe lrat_ret0_r hret0 hbudPos; have hbud1 := lrat_bud_sub1 hbudPos
      refine callLit hcurLt fun rcur _ hrcurOk => ?_; c0_hsplit_nobound
      · c0fg; exact hQ 1#64 (Or.inr rfl) fun _ => hcurImp (.lit hcurLt (hrcurOk hc))
      · obtain ⟨cnr, hcnr⟩ := lrat_nodeRec?_some_of_lt hcurLt
        have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcurLt hcnr; dsimp only at hcnb
        rcases hcnb with ⟨_, _, _, _, hca0Eq, hca1Eq, _, hcopEq, hcarEq, _,
          _, _, hcInl2B, _, _, _, _⟩
        c0fg; c0_hcall hAddr
        refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact hcurLt, hmBufs, ?_⟩
        obtain ⟨Rcnode, hmCnode⟩ :=
          focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt) hmBufs
        let craw := rawNodeRec in0 cert curBv.toNat
        change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) craw.toBytes ⋆ Rcnode) m
          at hmCnode; dsimp only; c0fg; refine wp_ld_nr_opar hmCnode (congrArg (_ + ·) rfl) ?_
        frecipe lrat_ret0_r hret0 hcor2B
        obtain ⟨hcopOr, hcar2⟩ := lrat_opAr_of_eq (raw := craw) hcopEq hcarEq hcor2B .or .inline2
        have hcChB : cnr.a0.toNat < curBv.toNat ∧ cnr.a1.toNat < curBv.toNat := by
          rcases hcInl2B hcar2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
          · rw [hcopOr] at hdt; exact absurd hdt (by decide)
          · exact ⟨h0, h1⟩
        have hca0Lt : cnr.a0.toNat < d.nNodes := Nat.lt_trans hcChB.1 hcurLt
        have hca1Lt : cnr.a1.toNat < d.nNodes := Nat.lt_trans hcChB.2 hcurLt
        refine wp_ld_nr_a0 hmCnode rfl (hca0Eq ▸ ?_)
        refine callLit (by simpa using hca0Lt) fun rca0 hr01ca0 hrca0Ok => ?_
        frecipe lrat_ret0 hret0 hrca0NeB
        have hrca01 : rca0 = 1#64 := hr01ca0.resolve_left hrca0NeB
        c0fg; refine wp_ld_nr_a1 hmCnode rfl (hca1Eq ▸ ?_)
        c0fg; exact ihC (cnr.a1.toBitVec, budBv - 1#64, ()) m hbud1
          ⟨rfl, hca1Lt, fun hA1 =>
            hcurImp (.orInline2 hcurLt hcnr hcopOr hcar2 hca0Lt (hrca0Ok hrca01) hA1)⟩
/-! ## 6. Workspace Carving, Premise Lookup, & `cpc_check_sub_lrat_wp` -/
private theorem wp_lrat_init_v2t_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {v2tPtr : BitVec 64} {mv : Nat} {v2tWs0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {kExit : Expr Val Cont [i64]}
    (hmvLt : mv < dimacsBound) (hlen : mv + 1 ≤ v2tWs0.length)
    (hm0 : (array (t := i32) v2tPtr v2tWs0 ⋆ R) m0)
    (hkExit : ∀ (v2tWs : List (BitVec 32)) (m' : Mem 64), v2tWs.length = v2tWs0.length →
      (∀ u : Nat, u ≤ mv → v2tWs.getD u noneId.toBitVec = noneId.toBitVec) →
      (array (t := i32) v2tPtr v2tWs ⋆ R) m' → wp Γ Q X kExit m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun vk =>
      .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var vk.fst, Arg.var (BitVec.ofNat 64
        mv), ())) fun cLe => .jnz (Arg.var cLe.fst)
        (.let_ (Op.mk (.mul i64) (Arg.var vk.fst, Arg.imm 4, ())) fun off =>
         .let_ (Op.mk (.add i64) (Arg.var v2tPtr, Arg.var off.fst, ())) fun addr =>
         .store (t := i32) (Arg.imm 4294967295) (Arg.var addr.fst)
           (.let_ (Op.mk (.add i64) (Arg.var vk.fst, Arg.imm 1, ())) fun vk1 =>
             .jump Js.fst (Arg.var vk1.fst, ()))) kExit) Blocks.nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hmvLt64 : mv < 2 ^ 64 := lrat_dim_lt64 hmvLt
  refine wp_loop_inv (ts := [i64]) (fun p ml => p.1.toNat ≤ mv + 1 ∧
      ∃ v2tWs : List (BitVec 32), v2tWs.length = v2tWs0.length ∧
        (∀ u : Nat, u < p.1.toNat → v2tWs.getD u noneId.toBitVec = noneId.toBitVec) ∧
        (array (t := i32) v2tPtr v2tWs ⋆ R) ml) (fun p _ => mv + 1 - p.1.toNat)
    (fun Jv hJv => by
      c0fg
      exact hJv (0#64, ()) m0 ⟨Nat.zero_le _, v2tWs0, rfl, fun _ h => absurd h (by simp), hm0⟩)
    (fun Jv p ml hInv hJv => by
      rcases p with ⟨vkBv, ⟨⟩⟩; rcases hInv with ⟨hvkLe, v2tWs, hwsL, hpref, hml⟩
      dsimp only; c0_hsplit_nobound
      · have hle : vkBv.toNat ≤ mv := by rwa [Nat.mod_eq_of_lt hmvLt64] at hc
        have hvkLt : vkBv.toNat < v2tWs.length := hwsL.symm ▸ Nat.lt_of_le_of_lt hle hlen
        have haddr := lrat_ptr_mul v2tPtr vkBv (k := 4) (by decide)
        c0fg; refine lrat_wp_store_array_u32_loc v2tPtr vkBv.toNat hvkLt hml
          (by dsimp [Arg.val]; exact haddr) fun m1 hm1 => ?_
        c0fg; have hvk1 : (vkBv + 1#64).toNat = vkBv.toNat + 1 :=
          lrat_bv64_succ (Nat.lt_succ_of_le hle) (lrat_dim_s_lt64 hmvLt)
        refine hJv (vkBv + 1#64, ()) m1 (by
          dsimp only; rw [hvk1]
          exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hle) (Nat.lt_succ_self _))
          ⟨hvk1.symm ▸ Nat.succ_le_succ hle, v2tWs.set vkBv.toNat (4294967295#32 : BitVec 32),
            by simp [hwsL], fun u hu => ?_, hm1⟩
        rw [hvk1] at hu
        exact lrat_getD_set_mem hvkLt _ _ rfl fun hne => hpref u (lrat_lt_of_lt_succ_ne hu hne)
      · have hgt : mv < vkBv.toNat := by
          rw [Nat.mod_eq_of_lt hmvLt64] at hc; exact Nat.lt_of_not_ge hc
        exact hkExit v2tWs ml hwsL (fun u hu => hpref u (Nat.lt_of_le_of_lt hu hgt)) hml)
private theorem wp_lrat_litmap_v2t_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {in0Ptr certPtr lmPtr v2tPtr nLitsBv mvBv totNBv : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {c : Cert} {allNodes : Array ValidNodeInfo}
    {lmOff nLits mv : Nat} {litMap : Array LitMapEntry} {v2tWs0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]}
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxEq : (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux)
    (hnodeBoundEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (haNodesSz : allNodes.size = (⟨p, c⟩ : DagView).nNodes)
    (hnodePack : ∀ nid (_h : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid))
    (htotN32 : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32) (_hmvB : mv < dimacsBound)
    (hnLitsBv : nLitsBv.toNat = nLits) (hnLitsMax : nLits ≤ 0x04000000)
    (hmvBv : mvBv.toNat = mv) (htotNBv : totNBv.toNat = (⟨p, c⟩ : DagView).nNodes)
    (hlmPtrEq : lmPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + lmOff))
    (hlmAuxBnd : lmOff + 8 * nLits ≤ c.header.auxBytes.toNat)
    (hauxEndBnd : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (hlen : mv + 1 ≤ v2tWs0.length)
    (hzero : ∀ u : Nat, u ≤ mv → v2tWs0.getD u noneId.toBitVec = noneId.toBitVec)
    (hlmSz : litMap.size = nLits)
    (hlmGet : ∀ k < nLits, litMap[k]? = some ⟨UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * k)).toNat,
      UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * k + 4)).toNat⟩)
    (hm0 : (array (t := i32) v2tPtr v2tWs0 ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ R)) m0)
    (hret0 : ∀ (v2tWs' : List (BitVec 32)) (m' : Mem 64), v2tWs'.length = v2tWs0.length →
      (array (t := i32) v2tPtr v2tWs' ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ R)) m' →
      Q (0#64, ()) m') (hkExit : ∀ v2tWs' m', v2tWs'.length = v2tWs0.length →
      VarToTidMapOk ⟨p, c⟩ mv litMap v2tWs' →
      (array (t := i32) v2tPtr v2tWs' ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ R)) m' →
      wp Γ Q X kExit m') : wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun iT =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var iT.fst, Arg.var nLitsBv, ()))
        fun cLt => .jnz (Arg.var cLt.fst)
          (.let_ (Op.mk (.shl i64) (Arg.var iT.fst, Arg.imm 3, ())) fun sh1 =>
           .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
             (Arg.var lmPtr, Arg.var sh1.fst, ()) fun vT =>
           .let_ (Op.mk (.shl i64) (Arg.var iT.fst, Arg.imm 3, ())) fun sh2 =>
           .let_ (Op.mk (.add i64) (Arg.var sh2.fst, Arg.imm 4, ())) fun sh2p4 =>
           .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
             (Arg.var lmPtr, Arg.var sh2p4.fst, ()) fun tT =>
           .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var vT.fst, Arg.imm 1, ()))
             fun cV0 => .jnz (Arg.var cV0.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var vT.fst, Arg.var mvBv, ()))
             fun cVM => .jnz (Arg.var cVM.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var tT.fst, Arg.var totNBv, ()))
             fun cTge => .jnz (Arg.var cTge.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.trunc 64 32) (Arg.var tT.fst, ())) fun t32 =>
            .call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
              (Arg.var in0Ptr, Arg.var certPtr, Arg.var t32.fst, ()) fun spT =>
            .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var spT.fst, Arg.imm 0, ()))
              fun cSp => .jnz (Arg.var cSp.fst) (.ret (Arg.imm 0, ()))
            (.let_ (Op.mk (.mul i64) (Arg.var vT.fst, Arg.imm 4, ())) fun vo1 =>
             .let_ (Op.mk (.add i64) (Arg.var v2tPtr, Arg.var vo1.fst, ())) fun va1 =>
             .load i32 (Arg.var va1.fst) fun oldV =>
             .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (Arg.var oldV, Arg.imm 4294967295, ()))
               fun cDup => .jnz (Arg.var cDup.fst) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.mul i64) (Arg.var vT.fst, Arg.imm 4, ())) fun vo2 =>
              .let_ (Op.mk (.add i64) (Arg.var v2tPtr, Arg.var vo2.fst, ())) fun va2 =>
              .let_ (Op.mk (.trunc 64 32) (Arg.var tT.fst, ())) fun t32' =>
              .store (t := i32) (Arg.var t32'.fst) (Arg.var va2.fst)
                (.let_ (Op.mk (.add i64) (Arg.var iT.fst, Arg.imm 1, ())) fun i1 =>
                 .jump Js.fst (Arg.var i1.fst, ())))))))) kExit) Blocks.nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) m0 := by
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  refine wp_loop_inv (ts := [i64]) (fun p ml => p.1.toNat ≤ nLits ∧
      ∃ (curLm : Array LitMapEntry) (v2tWs : List (BitVec 32)),
        v2tWs.length = v2tWs0.length ∧ curLm.size = p.1.toNat ∧
        (∀ k < p.1.toNat, curLm[k]? = litMap[k]?) ∧ VarToTidMapOk d mv curLm v2tWs ∧
        (array (t := i32) v2tPtr v2tWs ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ R)) ml)
    (fun p _ => nLits - p.1.toNat)
    (fun Ji hJi => by
      c0fg; exact hJi (0#64, ()) m0 ⟨Nat.zero_le _, #[], v2tWs0, rfl, rfl,
        fun _ hk => absurd hk (Nat.not_lt_zero _), lrat_varToTidMap_init hlen hzero, hm0⟩)
    (fun Ji p ml hInv hJi => by
      rcases p with ⟨iBv, ⟨⟩⟩
      rcases hInv with ⟨hiLe, curLm, v2tWs, hwsL, hcurSz, hcurGet, hv2tOk, hml⟩
      dsimp only; c0_hsplit_nobound
      · have hiLt : iBv.toNat < nLits := hnLitsBv ▸ hc
        have hiMax : iBv.toNat < 0x04000000 := Nat.lt_of_lt_of_le hiLt hnLitsMax
        have h8iLt : 8 * iBv.toNat < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hiMax (by decide)) (by decide)
        have hiShl3 : (iBv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * iBv.toNat := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          change iBv.toNat * 8 % 2 ^ 64 = 8 * iBv.toNat; rw [Nat.mul_comm, Nat.mod_eq_of_lt h8iLt]
        have hiShl3_4 : ((iBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat =
            8 * iBv.toNat + 4 := by
          rw [BitVec.toNat_add, hiShl3, show (4 : Val i64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right
              (Nat.mul_lt_mul_of_pos_left hiMax (by decide)) 4) (by decide))]
        rcases lrat_lm_bnds hiLt hlmAuxBnd hauxEndBnd with ⟨hc4, hc8, ha4, ha44⟩
        let hfail := hret0 v2tWs ml hwsL hml; c0fg; c0_hcall hAux32
        refine ⟨certPtr, cert, auxOff + lmOff,
          array (t := i32) v2tPtr v2tWs ⋆ bytes in0Ptr in0 ⋆ R, hlmPtrEq, hcertFit,
          hiShl3.symm ▸ hc4, (by fperm hml), ?_⟩
        dsimp (config := { zeta := false }) only; c0fg; c0_hcall hAux32
        refine ⟨certPtr, cert, auxOff + lmOff,
          array (t := i32) v2tPtr v2tWs ⋆ bytes in0Ptr in0 ⋆ R, hlmPtrEq, hcertFit,
          hiShl3_4.symm ▸ hc8, (by fperm hml), ?_⟩
        dsimp (config := { zeta := false }) only
        frecipe lrat_ret0 hfail hvPosB; frecipe lrat_ret0 hfail hvLeB
        frecipe lrat_ret0 hfail htidLtB
        let vRaw := auxRd32 cert (auxOff + lmOff + (iBv <<< (OfNat.ofNat 3 : Nat)).toNat)
        let tRaw :=
          auxRd32 cert (auxOff + lmOff + ((iBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat)
        have hv1 : 1 ≤ vRaw.toNat := Nat.le_of_not_lt hvPosB
        have hvLe : vRaw.toNat ≤ mv := hmvBv ▸ Nat.le_of_not_lt hvLeB
        have htidLt : tRaw.toNat < d.nNodes := htotNBv ▸ Nat.lt_of_not_ge htidLtB
        have htidSwNat : (BitVec.setWidth 32 tRaw).toNat = tRaw.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        c0fg; c0_hcall hSpack
        refine ⟨true, in0, cert,
          array (t := i32) v2tPtr v2tWs ⋆ R, hdag, by rw [hnodeBoundEq, htidSwNat]; exact htidLt,
          by rw [htidSwNat]; exact (hnodePack tRaw.toNat (by rw [haNodesSz]; exact htidLt)).1,
          by unfold cpcBufs; simp only [↓reduceIte]; fperm hml, ?_⟩
        dsimp only; frecipe lrat_ret0 hfail hspBoolB
        have hspBool : d.nodeSortExt tRaw.toNat = .bool := by
          have hsp0 : rawNodeSpack in0 cert (BitVec.setWidth 32 tRaw).toNat = 0#64 := hspBoolB
          rw [htidSwNat] at hsp0
          exact ((hnodePack tRaw.toNat (by rw [haNodesSz]; exact htidLt)).2.2).1.mp hsp0
        have haddr := lrat_ptr_mul v2tPtr vRaw (k := 4) (by decide)
        have hv2tIdx : vRaw.toNat < v2tWs.length := hwsL.symm ▸ Nat.lt_of_le_of_lt hvLe hlen
        c0fg; refine lrat_wp_load_array_u32_loc v2tPtr vRaw.toNat hv2tIdx hml
          (by dsimp [Arg.val]; exact haddr) ?_
        frecipe lrat_ret0 hfail hneDupB
        have hemp : v2tWs.getD vRaw.toNat noneId.toBitVec = noneId.toBitVec := by
          rw [lrat_getD_eq hv2tIdx]; exact hneDupB
        c0fg; refine lrat_wp_store_array_u32_loc v2tPtr vRaw.toNat hv2tIdx hml
          (by dsimp [Arg.val]; exact haddr) fun m1 hm1 => ?_
        c0fg; have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := lrat_bv64_succ hiMax (by decide)
        have hvAuxI : auxRd32 c.aux (lmOff + 8 * iBv.toNat) = vRaw := by
          dsimp only [vRaw]; rw [hiShl3, ← hauxEq, auxRd32_take ha4, auxRd32_drop, Nat.add_assoc]
        have htAuxI : auxRd32 c.aux (lmOff + 8 * iBv.toNat + 4) = tRaw := by
          dsimp only [tRaw]; rw [hiShl3_4, ← hauxEq, auxRd32_take ha44, auxRd32_drop]
          congr 1; rw [Nat.add_assoc lmOff, ← Nat.add_assoc auxOff]
        let vU : UInt32 := UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * iBv.toNat)).toNat
        let tU : UInt32 := UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * iBv.toNat + 4)).toNat
        have hvUN : vU.toNat = vRaw.toNat := by
          dsimp only [vU]; rw [hvAuxI, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        have htUN : tU.toNat = tRaw.toNat := by
          dsimp only [tU]; rw [htAuxI, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        have htUB : tU.toBitVec = BitVec.setWidth 32 tRaw := by
          apply BitVec.eq_of_toNat_eq; rw [UInt32.toNat_toBitVec, htUN, htidSwNat]
        have hstep := lrat_varToTidMap_step hv2tOk (hvUN ▸ hv1) (hvUN ▸ hvLe) (htUN ▸ htidLt)
          (htUN ▸ hspBool) (htUN.symm ▸ Nat.lt_of_lt_of_le htidLt
            (Nat.le_of_lt_succ htotN32)) (hvUN ▸ hemp)
        rw [hvUN, htUB] at hstep; refine hJi (iBv + 1#64, ()) m1 (by
          dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _))
          ⟨hi1.symm ▸ Nat.succ_le_of_lt hiLt, curLm.push ⟨vU, tU⟩,
            v2tWs.set vRaw.toNat (BitVec.setWidth 32 tRaw), by simp [hwsL], by simp [hcurSz, hi1],
            fun k hk => ?_, hstep, hm1⟩
        rw [hi1] at hk; by_cases hlt : k < iBv.toNat
        · rw [Array.getElem?_push_lt (hcurSz.symm ▸ hlt), ← Array.getElem?_eq_getElem]
          exact hcurGet k hlt
        · have hkEq : k = iBv.toNat :=
            Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.le_of_not_lt hlt)
          have hpush : (curLm.push ⟨vU, tU⟩)[iBv.toNat]? = some ⟨vU, tU⟩ := by
            rw [← hcurSz, Array.getElem?_push_size]
          subst hkEq; rw [hpush, hlmGet iBv.toNat hiLt]
      · have hiEqNl : iBv.toNat = nLits :=
          Nat.le_antisymm hiLe (Nat.le_of_not_lt (hnLitsBv ▸ hc))
        have hlmEq : curLm = litMap := by
          apply Array.ext
          · exact hcurSz.trans (hiEqNl.trans hlmSz.symm)
          · intro k hk1 hk2
            have hg := hcurGet k (hcurSz ▸ hk1)
            rw [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2] at hg
            exact Option.some.inj hg
        rw [hlmEq] at hv2tOk; exact hkExit v2tWs ml hwsL hv2tOk hml)
private theorem wp_lrat_zero_mark_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {totNodes : Nat} {totNBv markPtr : BitVec 64} {markWs0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]}
    (htotN32 : totNodes < 2 ^ 32) (htotNBv : totNBv.toNat = totNodes)
    (hlen : markWs0.length = totNodes)
    (hm0 : (array (t := i64) markPtr markWs0 ⋆ R) m0)
    (hkExit : ∀ markWs' m', markWs'.length = totNodes → MarkStampBounded markWs' totNodes 0 →
      (array (t := i64) markPtr markWs' ⋆ R) m' → wp Γ Q X kExit m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun mk =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var mk.fst, Arg.var totNBv, ()))
        fun cLt => .jnz (Arg.var cLt.fst)
          (.let_ (Op.mk (.mul i64) (Arg.var mk.fst, Arg.imm 8, ())) fun off =>
           .let_ (Op.mk (.add i64) (Arg.var markPtr, Arg.var off.fst, ())) fun addr =>
           .store (t := i64) (Arg.imm 0) (Arg.var addr.fst)
             (.let_ (Op.mk (.add i64) (Arg.var mk.fst, Arg.imm 1, ())) fun mk1 =>
              .jump Js.fst (Arg.var mk1.fst, ()))) kExit) Blocks.nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) m0 := by
  refine wp_loop_inv (ts := [i64]) (fun p ml => p.1.toNat ≤ totNodes ∧
      ∃ markWs : List (BitVec 64), markWs.length = totNodes ∧
        (∀ u : Nat, u < p.1.toNat → markWs.getD u 0#64 = 0#64) ∧
        (array (t := i64) markPtr markWs ⋆ R) ml) (fun p _ => totNodes - p.1.toNat)
    (fun Jm hJm => by
      c0fg; exact hJm (0#64, ()) m0 ⟨Nat.zero_le _, markWs0, hlen,
        fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)
    (fun Jm p ml hInv hJm => by
      rcases p with ⟨mkBv, ⟨⟩⟩; rcases hInv with ⟨hmkLe, markWs, hwsL, hpref, hml⟩
      dsimp only; c0_hsplit_nobound
      · have hlt : mkBv.toNat < totNodes := htotNBv ▸ hc
        have haddr := lrat_ptr_mul markPtr mkBv (k := 8) (by decide)
        c0fg; refine lrat_wp_store_array_u64 markPtr mkBv.toNat (hwsL.symm ▸ hlt) hml
          (by dsimp [Arg.val]; exact haddr) fun m1 hm1 => ?_
        c0fg; have hmk1 : (mkBv + 1#64).toNat = mkBv.toNat + 1 :=
          lrat_bv64_succ (Nat.lt_trans hlt htotN32) (by decide)
        refine hJm (mkBv + 1#64, ()) m1 (by
          dsimp only; rw [hmk1]; exact Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _))
          ⟨hmk1.symm ▸ Nat.succ_le_of_lt hlt, markWs.set mkBv.toNat 0#64, by simp [hwsL],
            fun u hu => ?_, hm1⟩
        rw [hmk1] at hu; exact lrat_getD_set_mem (hwsL.symm ▸ hlt) _ _ rfl fun hne =>
          hpref u (lrat_lt_of_lt_succ_ne hu hne)
      · have hmkEq : mkBv.toNat = totNodes :=
          Nat.le_antisymm hmkLe (Nat.le_of_not_lt (htotNBv ▸ hc))
        exact hkExit markWs ml hwsL (lrat_markStamp_zero totNodes markWs hwsL
          fun u hu => hpref u (hmkEq ▸ hu)) hml)
private theorem wp_lrat_stamp_clause_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {d : DagView} {mv : Nat} {litMap : Array LitMapEntry} {v2tWs : List (BitVec 32)}
    {clWs markWs0 : List (BitVec 64)} {cl : CNF.Clause Nat}
    {clBuf v2tPtr markPtr nClBv stampBv : BitVec 64} {nClNat stamp : Nat}
    {R : Mem 64 → Prop} {kExit : Expr Val Cont [i64]}
    (_hmvB : mv < dimacsBound) (_htotN32 : d.nNodes < 2 ^ 32)
    (hv2tOk : VarToTidMapOk d mv litMap v2tWs) (hcl64 : 8 * clWs.length < 2 ^ 64)
    (hnClBv : nClBv = BitVec.ofNat 64 nClNat) (hnClLe : nClNat ≤ clWs.length)
    (hclLits : cl.literals = (clWs.take nClNat).map decodeLratClCode)
    (hclBnd : ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv)
    (hstampBv : stampBv = BitVec.ofNat 64 stamp) (hs1 : 1 ≤ stamp) (hs32 : stamp < 2 ^ 32)
    (hbnd0 : MarkStampBounded markWs0 d.nNodes (stamp - 1))
    (hm0 : (array (t := i64) clBuf clWs ⋆
      (array (t := i32) v2tPtr v2tWs ⋆ (array (t := i64) markPtr markWs0 ⋆ R))) m0)
    (hkExit : ∀ markWs' m', markWs'.length = d.nNodes →
      MarkStampOk d litMap cl.literals markWs' stamp → (array (t := i64) clBuf clWs ⋆
        (array (t := i32) v2tPtr v2tWs ⋆ (array (t := i64) markPtr markWs' ⋆ R))) m' →
      wp Γ Q X kExit m') : wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun jT =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var jT.fst, Arg.var nClBv, ()))
        fun cLt => .jnz (Arg.var cLt.fst)
          (.let_ (Op.mk (.mul i64) (Arg.var jT.fst, Arg.imm 8, ())) fun jOff =>
           .let_ (Op.mk (.add i64) (Arg.var clBuf, Arg.var jOff.fst, ())) fun clA =>
           .load i64 (Arg.var clA.fst) fun code =>
           .let_ (Op.mk (.lshr i64) (Arg.var code, Arg.imm 1, ())) fun vT =>
           .let_ (Op.mk (.mul i64) (Arg.var vT.fst, Arg.imm 4, ())) fun vOff =>
           .let_ (Op.mk (.add i64) (Arg.var v2tPtr, Arg.var vOff.fst, ())) fun vA =>
           .load i32 (Arg.var vA.fst) fun mtid =>
           .group (sig := [[]]) (fun _Js1 => Blocks.cons (fun _ =>
             .let_ (Op.mk (.add i64) (Arg.var jT.fst, Arg.imm 1, ())) fun j1 =>
             .jump Js.fst (Arg.var j1.fst, ())) Blocks.nil) (fun Js1 =>
             .let_ (Op.mk (.cmp .ne i32 .bool (by decide))
               (Arg.var mtid, Arg.imm 4294967295, ())) fun cNe => .jnz (Arg.var cNe.fst)
               (.let_ (Op.mk (.zext 32 64) (Arg.var mtid, ())) fun m64 =>
                .let_ (Op.mk (.mul i64) (Arg.var m64.fst, Arg.imm 8, ())) fun mOff =>
                .let_ (Op.mk (.add i64) (Arg.var markPtr, Arg.var mOff.fst, ())) fun mA =>
                .load i64 (Arg.var mA.fst) fun oldM =>
                .group (sig := [[]]) (fun _Js2 => Blocks.cons (fun _ => .jump Js1.fst ())
                  Blocks.nil) (fun Js2 =>
                  .let_ (Op.mk (.and i64) (Arg.var code, Arg.imm 1, ())) fun bit =>
                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var bit.fst, Arg.imm 0, ()))
                    fun cPos => .jnz (Arg.var cPos.fst)
                      (.let_ (Op.mk (.zext 32 64) (Arg.var mtid, ())) fun m64a =>
                       .let_ (Op.mk (.mul i64) (Arg.var m64a.fst, Arg.imm 8, ())) fun mOffa =>
                       .let_ (Op.mk (.add i64) (Arg.var markPtr, Arg.var mOffa.fst, ())) fun mAa =>
                       .let_ (Op.mk (.and i64) (Arg.var oldM,
                         Arg.imm 18446744069414584320, ())) fun hi =>
                       .let_ (Op.mk (.or i64) (Arg.var hi.fst, Arg.var stampBv, ())) fun nw =>
                       .store (t := i64) (Arg.var nw.fst) (Arg.var mAa.fst) (.jump Js2.fst ()))
                      (.let_ (Op.mk (.zext 32 64) (Arg.var mtid, ())) fun m64b =>
                       .let_ (Op.mk (.mul i64) (Arg.var m64b.fst, Arg.imm 8, ())) fun mOffb =>
                       .let_ (Op.mk (.add i64) (Arg.var markPtr, Arg.var mOffb.fst, ())) fun mAb =>
                       .let_ (Op.mk (.and i64) (Arg.var oldM, Arg.imm 4294967295, ())) fun lo =>
                       .let_ (Op.mk (.shl i64) (Arg.var stampBv, Arg.imm 32, ())) fun sh =>
                       .let_ (Op.mk (.or i64) (Arg.var lo.fst, Arg.var sh.fst, ())) fun nw =>
                       .store (t := i64) (Arg.var nw.fst) (Arg.var mAb.fst) (.jump Js2.fst ()))))
               (.jump Js1.fst ()))) kExit) Blocks.nil)
      (fun Js => .jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hnClFit : nClNat ≤ clWs.length := hnClLe; have hclLen : cl.literals.length = nClNat := by
    rw [hclLits, List.length_map, List.length_take_of_le hnClFit]
  have hnClLt64 : nClNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hnClLe (Nat.le_mul_of_pos_left _ (by decide))) hcl64
  have hnCl64 : nClBv.toNat = nClNat := by rw [hnClBv, bv64_ofNat_toNat_of_lt hnClLt64]
  refine wp_loop_inv (ts := [i64]) (fun p ml => p.1.toNat ≤ nClNat ∧
      ∃ markWs : List (BitVec 64), markWs.length = d.nNodes ∧
        MarkStampOk d litMap (cl.literals.take p.1.toNat) markWs stamp ∧
        (array (t := i64) clBuf clWs ⋆
          (array (t := i32) v2tPtr v2tWs ⋆ (array (t := i64) markPtr markWs ⋆ R))) ml)
    (fun p _ => nClNat - p.1.toNat)
    (fun Jj hJj => by
      c0fg; exact hJj (0#64, ()) m0 ⟨Nat.zero_le _, markWs0, hbnd0.1,
        lrat_markStamp_next_clause hs1 hs32 hbnd0, hm0⟩)
    (fun Jj p ml hInv hJj => by
      rcases p with ⟨jBv, ⟨⟩⟩; rcases hInv with ⟨hjLe, markWs, hmarkL, hok, hml⟩
      dsimp only; c0_hsplit_nobound
      · have hjLt : jBv.toNat < nClNat := hnCl64 ▸ hc
        have hjCl : jBv.toNat < clWs.length := Nat.lt_of_lt_of_le hjLt hnClFit
        have hjLit : jBv.toNat < cl.literals.length := hclLen.symm ▸ hjLt
        have hjClAddr := lrat_ptr_mul clBuf jBv (k := 8) (by decide)
        c0fg; refine lrat_wp_load_array_u64 clBuf jBv.toNat hjCl hml
          (by dsimp [Arg.val]; exact hjClAddr) ?_
        let code := clWs[jBv.toNat]'hjCl
        have hjLitEq : cl.literals[jBv.toNat]'hjLit = decodeLratClCode code := by
          simp [hclLits, List.getElem_take]; rfl
        have hjBnd : 1 ≤ (code >>> 1).toNat ∧ (code >>> 1).toNat ≤ mv := by
          have hmem : decodeLratClCode code ∈ cl.literals := by
            rw [← hjLitEq]; exact List.getElem_mem hjLit
          have hb := hclBnd _ hmem; simpa [decodeLratClCode] using hb
        have hstepTake : cl.literals.take (jBv.toNat + 1) =
            cl.literals.take jBv.toNat ++ [decodeLratClCode code] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjLit, Option.toList_some, hjLitEq]
        have hvShift : (code >>> (OfNat.ofNat 1 : Nat)) * 4#64 =
            BitVec.ofNat 64 (4 * (code >>> 1).toNat) := by
          simpa using congrArg (· - 0#64) (lrat_ptr_mul 0#64 (code >>> 1) (k := 4) (by decide))
        have hmV2t : (array (t := i32) v2tPtr v2tWs ⋆
            (array (t := i64) clBuf clWs ⋆ (array (t := i64) markPtr markWs ⋆ R))) ml :=
          (by fperm hml)
        have hvIdx : (code >>> 1).toNat < v2tWs.length := Nat.lt_of_le_of_lt hjBnd.2 hv2tOk.1
        c0fg; refine lrat_wp_load_array_u32_loc v2tPtr (code >>> 1).toNat hvIdx hmV2t
          (by dsimp [Arg.val]; rw [hvShift]) ?_
        let mtid := v2tWs[(code >>> 1).toNat]'hvIdx
        have hmtidGet : v2tWs.getD (code >>> 1).toNat noneId.toBitVec = mtid := lrat_getD_eq hvIdx
        refine wp_join0 (fun m1 => ∃ markWs1 : List (BitVec 64), markWs1.length = d.nNodes ∧
            MarkStampOk d litMap (cl.literals.take (jBv.toNat + 1)) markWs1 stamp ∧
            (array (t := i64) clBuf clWs ⋆
              (array (t := i32) v2tPtr v2tWs ⋆ (array (t := i64) markPtr markWs1 ⋆ R))) m1)
          (fun J1 m1 h1 => by
            rcases h1 with ⟨markWs1, hm1L, hok1, hm1⟩
            dsimp only; c0fg
            have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := lrat_bv64_succ hjLt hnClLt64
            exact hJj (jBv + 1#64, ()) m1 (by
              dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _))
              ⟨hj1.symm ▸ Nat.succ_le_of_lt hjLt, markWs1, hm1L, by rw [hj1]; exact hok1, hm1⟩)
          (fun J1 hJ1 => by
            c0_hsplit_nobound; rotate_left
            · c0fg; exact hJ1 ml ⟨markWs, hmarkL, hstepTake ▸ lrat_markStamp_step_none hok _, hml⟩
            have hneNone : mtid ≠ noneId.toBitVec := hc; have htidLt : mtid.toNat < d.nNodes := by
              have hm := hv2tOk.2.2.2 (code >>> 1).toNat hjBnd.2
              rw [hmtidGet] at hm; simp only [hneNone, ↓reduceIte] at hm
              rcases hm with ⟨_, _, _, hid, hlt⟩; have := congrArg BitVec.toNat hid
              rw [UInt32.toNat_toBitVec] at this; exact this ▸ hlt
            have hmkIdx : mtid.toNat < markWs.length := hmarkL.symm ▸ htidLt
            have hmAddr : markPtr + BitVec.setWidth 64 mtid * 8#64 =
                markPtr + BitVec.ofNat 64 (8 * mtid.toNat) := by rw [lrat_mark_idx_mul8]
            have hmMk : (array (t := i64) markPtr markWs ⋆
                (array (t := i64) clBuf clWs ⋆ (array (t := i32) v2tPtr v2tWs ⋆ R))) ml :=
              (by fperm hml)
            c0fg; refine lrat_wp_load_array_u64 markPtr mtid.toNat hmkIdx hmMk
              (by dsimp [Arg.val]; exact hmAddr) ?_
            refine wp_join0 (fun m1 => ∃ markWs1 : List (BitVec 64), markWs1.length = d.nNodes ∧
                MarkStampOk d litMap (cl.literals.take (jBv.toNat + 1)) markWs1 stamp ∧
                (array (t := i64) clBuf clWs ⋆
                  (array (t := i32) v2tPtr v2tWs ⋆ (array (t := i64) markPtr markWs1 ⋆ R))) m1)
              (fun J2 m1 h => by c0fg; exact hJ1 m1 h)
              (fun J2 hJ2 => by
                have hDone : ∀ (m1 : Mem 64) (nw : BitVec 64),
                    (array (t := i64) markPtr (markWs.set mtid.toNat nw) ⋆ (array (t := i64) clBuf
                      clWs ⋆ (array (t := i32) v2tPtr v2tWs ⋆ R))) m1 →
                    nw = (let old := markWs[mtid.toNat]'hmkIdx
                      if (code &&& 1#64) = 0#64 then (old &&& 0xFFFFFFFF00000000#64) ||| stampBv
                      else (old &&& 0xFFFFFFFF#64) ||| (stampBv <<< 32)) →
                    wp Γ Q X (.jump J2 ()) m1 := fun m1 nw hm1 hnw => by
                  c0fg; rw [← lrat_getD_eq hmkIdx (dflt := 0#64), hstampBv] at hnw
                  exact hJ2 m1 ⟨markWs.set mtid.toNat nw, by simp [hmarkL],
                    hstepTake ▸ lrat_markStamp_step_hit hv2tOk hok
                      hs32 code hjBnd.2 mtid hmtidGet hneNone htidLt _ (by rw [hnw]), by fperm hm1⟩
                c0_hsplit_nobound
                · c0fg; refine lrat_wp_store_array_u64 markPtr mtid.toNat hmkIdx hmMk
                    (by dsimp [Arg.val]; exact hmAddr) fun m1 hm1 => by
                    dsimp only [Arg.val] at hm1; refine hDone m1 _ hm1 ?_
                    dsimp only; simp only [show (code &&& 1#64) = 0#64 from hc, ↓reduceIte]; rfl
                · c0fg; refine lrat_wp_store_array_u64 markPtr mtid.toNat hmkIdx hmMk
                    (by dsimp [Arg.val]; exact hmAddr) fun m1 hm1 => by
                    dsimp only [Arg.val] at hm1; refine hDone m1 _ hm1 ?_
                    dsimp only; simp only [show (code &&& 1#64) ≠ 0#64 from hc, ↓reduceIte]; rfl))
      · have hjEq : jBv.toNat = nClNat :=
          Nat.le_antisymm hjLe (Nat.le_of_not_lt (hnCl64 ▸ hc))
        rw [hjEq, List.take_of_length_le (Nat.le_of_eq hclLen)] at hok
        exact hkExit markWs ml hmarkL hok hml)
private theorem wp_lrat_prem_mark_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {d : DagView} {litMap : Array LitMapEntry} {cl : CNF.Clause Nat}
    {s : StepRec} {premTerms : List TermId} {factWs : List (BitVec 32)} {cert : List UInt8}
    {certPtr stepPtr factArr ciBv totNBv : BitVec 64} {np32 : BitVec 32}
    {stepIdx stepOff pos : Nat} {R : Mem 64 → Prop}
    (kCheck : Tup Cont [[i32]] → Tup Val [i32, i32] → Val i32 → Expr Val Cont [i64])
    (kNext : Expr Val Cont [i64])
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)))
    (hstep4 : stepOff % 4 = 0)
    (hnextLe : stepOff + 4 * (pos + 4 + s.header.nPrem.toNat) ≤ cert.length)
    (hpremSz : s.prems.size = s.header.nPrem.toNat)
    (hnpEq : s.header.nPrem.toBitVec = np32)
    (hnPrem32 : s.header.nPrem.toNat + 1 < 2 ^ 32)
    (hpremsAt : ∀ (j : Nat) (hj : j < s.prems.size),
      s.prems[j] = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4 + j)))
    (hresPrems : rawResolvePrems? stepIdx (decodeRawFacts factWs stepIdx) s.prems.toList =
      some premTerms) (hnStepsLeFact : stepIdx ≤ factWs.length)
    (_htotN32 : d.nNodes < 2 ^ 32) (htotNBv : totNBv.toNat = d.nNodes)
    (hm0 : (bytes certPtr cert ⋆ (array (t := i32) factArr factWs ⋆ R)) m0)
    (hret0 : Q (0#64, ()) m0)
    (hkNext : (∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat) →
      wp Γ Q X kNext m0)
    (hkCheck : ∀ (J : Tup Cont [[i32]]) (et : Tup Val [i32, i32]) (ftidBv : Val i32),
      et.fst = 0#32 → ftidBv.toNat < d.nNodes → UInt32.ofBitVec ftidBv ∈ premTerms →
      (∀ newEnt : Val i32, (newEnt = 0#32 ∨ newEnt = 1#32) →
        (newEnt = 1#32 → DagFormulaEntailsClause d litMap cl.literals ftidBv.toNat) →
        J.fst (newEnt, ()) m0) → wp Γ Q X (kCheck J et ftidBv) m0) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun hintT =>
      .group (sig := [[i32, i32]]) (fun JsP => Blocks.cons (fun etT =>
        .group (sig := [[]]) (fun _Js1 => Blocks.cons (fun _ =>
          .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var etT.fst, Arg.imm 0, ()))
            fun c0 => .jnz (Arg.var c0.fst) (.ret (Arg.imm 0, ())) kNext) Blocks.nil)
        (fun Js1 => .let_ (Op.mk (.cmp .ule i32 .bool (by decide))
            (Arg.var etT.snd.fst, Arg.var np32, ())) fun cLe => .jnz (Arg.var cLe.fst)
            (.let_ (Op.mk (.cmp .eq i32 .bool (by decide))
              (Arg.var etT.fst, Arg.imm 0, ())) fun cE0 => .jnz (Arg.var cE0.fst)
              (.group (sig := [[i32]]) (fun _Js2 => Blocks.cons (fun pT =>
                .group (sig := [[i32]]) (fun _Js3 => Blocks.cons (fun neT =>
                  .let_ (Op.mk (.add i32) (Arg.var etT.snd.fst, Arg.imm 1, ())) fun tr1 =>
                  .jump JsP.fst (Arg.var neT.fst, Arg.var tr1.fst, ())) Blocks.nil) (fun Js3 =>
                  .let_ (Op.mk (.cmp .ult i32 .bool (by decide))
                    (Arg.var pT.fst, Arg.var np32, ())) fun cPLt => .jnz (Arg.var cPLt.fst)
                    (.let_ (Op.mk (.zext 32 64) (Arg.var pT.fst, ())) fun p64 =>
                     .let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var p64.fst, ())) fun idx =>
                     .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
                       (Arg.var stepPtr, Arg.var idx.fst, ()) fun pidT =>
                     .let_ (Op.mk (.zext 32 64) (Arg.var pidT.fst, ())) fun pid64 =>
                     .let_ (Op.mk (.mul i64) (Arg.var pid64.fst, Arg.imm 4, ())) fun fOff =>
                     .let_ (Op.mk (.add i64) (Arg.var factArr, Arg.var fOff.fst, ())) fun fA =>
                     .load i32 (Arg.var fA.fst) fun ftidT =>
                     .group (sig := [[i32]]) (fun _Js4 => Blocks.cons (fun rT =>
                       .jump Js3.fst (Arg.var rT.fst, ())) Blocks.nil) (fun Js4 =>
                       .let_ (Op.mk (.zext 32 64) (Arg.var ftidT, ())) fun ft64 =>
                       .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
                         (Arg.var ft64.fst, Arg.var totNBv, ())) fun cFt => .jnz (Arg.var cFt.fst)
                         (kCheck Js4 etT ftidT)
                         (.jump Js4.fst (Arg.var etT.fst, ()))))
                    (.jump Js3.fst (Arg.var etT.fst, ())))) Blocks.nil) (fun Js2 =>
                .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                  (Arg.var etT.snd.fst, Arg.imm 0, ())) fun cT0 => .jnz (Arg.var cT0.fst)
                  (.jump Js2.fst (Arg.var hintT.fst, ()))
                  (.let_ (Op.mk (.sub i32) (Arg.var etT.snd.fst, Arg.imm 1, ())) fun tm1 =>
                   .jump Js2.fst (Arg.var tm1.fst, ())))) (.jump Js1.fst ()))
            (.jump Js1.fst ()))) Blocks.nil)
      (fun JsP => .jump JsP.fst (Arg.imm 0, Arg.imm 0, ()))) Blocks.nil) (fun Js =>
        .let_ (Op.mk (.zext 32 64) (Arg.var np32, ())) fun np64 =>
        .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ciBv, Arg.var np64.fst, ()))
          fun cCi => .jnz (Arg.var cCi.fst)
          (.let_ (Op.mk (.trunc 64 32) (Arg.var ciBv, ())) fun ci32 =>
           .jump Js.fst (Arg.var ci32.fst, ())) (.jump Js.fst (Arg.var np32, ())))) m0 := by
  refine wp_join_same_uncond (fun Js hintT => ?_) (fun Js hJs => by
    c0_hsplit_nobound <;> (c0fg; exact hJs _))
  refine wp_loop_inv (ts := [i32, i32]) (fun p ml => ml = m0 ∧
      p.2.1.toNat ≤ s.header.nPrem.toNat + 1 ∧ (p.1 = 0#32 ∨ p.1 = 1#32) ∧
      (p.1 = 1#32 → ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat))
    (fun p _ => s.header.nPrem.toNat + 1 - p.2.1.toNat)
    (fun Jp hJp => by
      c0fg
      exact hJp (0#32, 0#32, ()) m0 ⟨rfl, Nat.zero_le _, Or.inl rfl, fun h => absurd h (by decide)⟩)
    (fun Jp p ml hInv hJp => ?_)
  rcases p with ⟨entBv, tryBv, ⟨⟩⟩; rcases hInv with ⟨hml, htryLe, hent01, hentOk⟩
  subst ml; refine wp_join0_same
    (entBv = 1#32 → ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat)
    (fun _ hOk => by
      frecipe lrat_ret0 hret0 hne0
      exact hkNext (hOk (hent01.resolve_left hne0))) (fun Jexit hJexit => ?_)
  c0_hsplit_nobound; rotate_left; · c0fg; exact hJexit hentOk
  have htrLeB := hc; c0_hsplit_nobound; rotate_left; · c0fg; exact hJexit hentOk
  have he0B := hc
  have hnpNat : np32.toNat = s.header.nPrem.toNat := by rw [← hnpEq, UInt32.toNat_toBitVec]
  have htrLeNp : tryBv.toNat ≤ s.header.nPrem.toNat := hnpNat ▸ htrLeB
  refine wp_join_same_uncond (fun _ p => ?_) (fun Js2 hJs2 => by
    c0_hsplit_nobound <;> (c0fg; exact hJs2 _))
  rcases p with ⟨pBv, ⟨⟩⟩
  refine wp_join_same (fun q => (q.1 = 0#32 ∨ q.1 = 1#32) ∧
      (q.1 = 1#32 → ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat))
    (fun _ q hq => by
      rcases q with ⟨neBv, ⟨⟩⟩; rcases hq with ⟨hne01, hneOk⟩
      c0fg; have htr1 : (tryBv + 1#32).toNat = tryBv.toNat + 1 := lrat_bv32_succ_le htrLeNp hnPrem32
      exact hJp (neBv, tryBv + 1#32, ()) m0 (by
        dsimp only; rw [htr1]
        exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le htrLeNp) (Nat.lt_succ_self _))
        ⟨rfl, htr1.symm ▸ Nat.succ_le_succ htrLeNp, hne01, hneOk⟩) (fun Js3 hJs3 => ?_)
  c0_hsplit_nobound; rotate_left; · c0fg; exact hJs3 (entBv, ()) ⟨hent01, hentOk⟩
  have hpLt : pBv.toNat < s.header.nPrem.toNat := hnpNat ▸ hc
  have hpLtSz : pBv.toNat < s.prems.size := by rw [hpremSz]; exact hpLt
  have h4p : ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat = 4 + pBv.toNat := by
    rw [bv64_add_toNat (by rw [show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
                           exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left pBv.isLt 4) (by decide)),
      show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
  have hpremRd : 4 * (stepOff / 4 + pos + (4 + pBv.toNat)) + 4 ≤ cert.length := by
    have heq : 4 * (stepOff / 4 + pos + (4 + pBv.toNat)) + 4 =
        stepOff + 4 * (pos + 4 + (pBv.toNat + 1)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstep4), Nat.add_assoc (stepOff + 4 * pos),
        Nat.add_assoc (4 * 4), ← Nat.mul_succ 4, Nat.add_assoc stepOff, ← Nat.mul_add,
        ← Nat.mul_add, Nat.add_assoc pos 4]
    exact heq ▸ Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.add_le_add_left (Nat.succ_le_of_lt hpLt) (pos + 4))) stepOff) hnextLe
  c0fg; c0_hcall hRd32
  refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, h4p.symm ▸ hpremRd, hm0, ?_⟩
  dsimp only; have hpidEq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + ((4 : Val i64) +
      BitVec.setWidth 64 pBv).toNat)) = (s.prems[pBv.toNat]'hpLtSz).toBitVec := by
    rw [h4p, ← Nat.add_assoc (stepOff / 4 + pos) 4 pBv.toNat, hpremsAt pBv.toNat hpLtSz]; rfl
  rw [hpidEq]
  rcases rawResolvePrems?_getElem hresPrems hnStepsLeFact pBv.toNat (by simpa using hpLtSz) with
    ⟨hpidFw, _, _, hftidMem⟩
  simp only [Array.getElem_toList] at hpidFw hftidMem; let pid := s.prems[pBv.toNat]'hpLtSz
  have hmFact : (array (t := i32) factArr factWs ⋆ (bytes certPtr cert ⋆ R)) m0 := (by fperm hm0)
  c0fg; refine lrat_wp_load_array_u32_loc factArr pid.toNat hpidFw hmFact
    (by dsimp [Arg.val, pid]; rw [lrat_bv32_mul4, UInt32.toNat_toBitVec]) ?_
  let ftidBv := factWs[pid.toNat]'hpidFw; refine wp_join_same (fun q => (q.1 = 0#32 ∨ q.1 = 1#32) ∧
      (q.1 = 1#32 → ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat))
    (fun _ q hr => by rcases q with ⟨rBv, ⟨⟩⟩; c0fg; exact hJs3 (rBv, ()) hr)
    (fun Js4 hJs4 => ?_)
  c0_hsplit_nobound; rotate_left; · c0fg; exact hJs4 (entBv, ()) ⟨hent01, hentOk⟩
  have hftLt : ftidBv.toNat < d.nNodes := by
    rw [← htotNBv, ← Nat.mod_eq_of_lt (Nat.lt_trans ftidBv.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    exact hc
  exact hkCheck (Js4, ()) (entBv, tryBv, ()) ftidBv he0B hftLt hftidMem
    fun newEnt h01 hnewOk => hJs4 (newEnt, ()) ⟨h01, fun h1 => ⟨UInt32.ofBitVec ftidBv, hftidMem,
      hnewOk h1⟩⟩
private noncomputable def lratNodeAddrExpr (in0Ptr certPtr : Val i64) (ph : CpcProbHdr)
    (ch : CpcCertHdr)
    (tid : Val i32) (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _Js => Blocks.cons k Blocks.nil) (fun Js =>
    .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun zt =>
    .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
      (Arg.var zt.fst, Arg.var (BitVec.setWidth 64 ph.n_nodes), ())) fun cLt =>
    .jnz (Arg.var cLt.fst) (.let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun z1 =>
       .let_ (Op.mk (.shl i64) (Arg.var z1.fst, Arg.imm 4, ())) fun sh =>
       .let_ (Op.mk (.add i64) (Arg.var (in0Ptr + 64 + (BitVec.setWidth 64 ph.n_sorts +
         BitVec.setWidth 64 ph.n_syms) <<< OfNat.ofNat 4), Arg.var sh.fst, ())) fun ad =>
       .jump Js.fst (Arg.var ad.fst, ()))
      (.let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun z2 => .let_ (Op.mk (.sub i64)
         (Arg.var z2.fst, Arg.var (BitVec.setWidth 64 ph.n_nodes), ())) fun sb =>
       .let_ (Op.mk (.shl i64) (Arg.var sb.fst, Arg.imm 4, ())) fun sh =>
       .let_ (Op.mk (.add i64) (Arg.var (certPtr + 64 + (BitVec.setWidth 64 ch.n_sorts_x +
         BitVec.setWidth 64 ch.n_syms_x) <<< OfNat.ofNat 4), Arg.var sh.fst, ())) fun ad =>
       .jump Js.fst (Arg.var ad.fst, ())))
private noncomputable def lratPoolBaseExpr (in0Ptr certPtr : Val i64) (ph : CpcProbHdr)
    (ch : CpcCertHdr)
    (tid : Val i32) (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _Js => Blocks.cons k Blocks.nil) (fun Js =>
    .let_ (Op.mk (.zext 32 64) (Arg.var tid, ())) fun zt =>
    .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
      (Arg.var zt.fst, Arg.var (BitVec.setWidth 64 ph.n_nodes), ())) fun cLt =>
    .jnz (Arg.var cLt.fst)
      (.let_ (Op.mk (.shl i64) (Arg.var (BitVec.setWidth 64 ph.n_nodes), Arg.imm 4, ())) fun sh =>
       .let_ (Op.mk (.add i64) (Arg.var (in0Ptr + 64 + (BitVec.setWidth 64 ph.n_sorts +
         BitVec.setWidth 64 ph.n_syms) <<< OfNat.ofNat 4), Arg.var sh.fst, ())) fun ad =>
       .jump Js.fst (Arg.var ad.fst, ()))
      (.let_ (Op.mk (.add i64) (Arg.var certPtr, Arg.imm 16, ())) fun p16 =>
       .load i32 (Arg.var p16.fst) fun nx =>
       .let_ (Op.mk (.zext 32 64) (Arg.var nx, ())) fun nx64 =>
       .let_ (Op.mk (.shl i64) (Arg.var nx64.fst, Arg.imm 4, ())) fun sh =>
       .let_ (Op.mk (.add i64) (Arg.var (certPtr + 64 + (BitVec.setWidth 64 ch.n_sorts_x +
         BitVec.setWidth 64 ch.n_syms_x) <<< OfNat.ofNat 4), Arg.var sh.fst, ())) fun ad =>
       .jump Js.fst (Arg.var ad.fst, ())))
private noncomputable def lratChkHitExpr (in0Ptr certPtr markPtrC : Val i64) (ph : CpcProbHdr)
    (ch : CpcCertHdr) (stampBv : Val i64) (chkBv : Val i32)
    (kHit : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _Js => Blocks.cons kHit Blocks.nil) (fun JsHit =>
    .let_ (Op.mk (.zext 32 64) (Arg.var chkBv, ())) fun zc =>
    .let_ (Op.mk (.mul i64) (Arg.var zc.fst, Arg.imm 8, ())) fun mc =>
    .let_ (Op.mk (.add i64) (Arg.var markPtrC, Arg.var mc.fst, ())) fun ac =>
    .load i64 (Arg.var ac.fst) fun ldc =>
    .let_ (Op.mk (.and i64) (Arg.var ldc, Arg.imm 4294967295, ())) fun loc =>
    .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var loc.fst, Arg.var stampBv, ())) fun cH =>
    .jnz (Arg.var cH.fst) (.jump JsHit.fst (Arg.imm 1, ()))
      (lratNodeAddrExpr in0Ptr certPtr ph ch chkBv fun xAddr =>
        .group (sig := [[i64]]) (fun _Js => Blocks.cons (fun r =>
          .jump JsHit.fst (Arg.var r.fst, ())) Blocks.nil) (fun JsX =>
        .let_ (Op.mk (.add i64) (Arg.var xAddr.fst, Arg.imm 8, ())) fun pOp =>
        .load i32 (Arg.var pOp.fst) fun xop =>
        .let_ (Op.mk (.shl i32) (Arg.imm 1, Arg.imm 16, ())) fun s16 =>
        .let_ (Op.mk (.or i32) (Arg.imm 8, Arg.var s16.fst, ())) fun opN =>
        .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var xop, Arg.var opN.fst, ())) fun cN =>
        .jnz (Arg.var cN.fst) (.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun r =>
            .jump JsX.fst (Arg.var r.fst, ())) Blocks.nil) (fun JsNeg =>
           .load i32 (Arg.var xAddr.fst) fun xa0 =>
           .let_ (Op.mk (.zext 32 64) (Arg.var xa0, ())) fun za0 =>
           .let_ (Op.mk (.mul i64) (Arg.var za0.fst, Arg.imm 8, ())) fun ma0 =>
           .let_ (Op.mk (.add i64) (Arg.var markPtrC, Arg.var ma0.fst, ())) fun aa0 =>
           .load i64 (Arg.var aa0.fst) fun lda0 =>
           .let_ (Op.mk (.lshr i64) (Arg.var lda0, Arg.imm 32, ())) fun hia0 =>
           .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
             (Arg.var hia0.fst, Arg.var stampBv, ())) fun cNeg =>
           .jnz (Arg.var cNeg.fst) (.jump JsNeg.fst (Arg.imm 1, ()))
             (.jump JsNeg.fst (Arg.imm 0, ())))) (.jump JsX.fst (Arg.imm 0, ())))))
private noncomputable def lratModeStepExpr (in0Ptr certPtr markPtrC : Val i64) (ph : CpcProbHdr)
    (ch : CpcCertHdr) (stampBv : Val i64) (p1 : Tup Val [i32, i32, i32, i32])
    (pBase : Tup Val [i64]) (nCh : Tup Val [i32]) (st : Tup Val [i32, i32, i32, i32, i64])
    (k8 : Tup Val [i32, i32, i32, i32, i32, i32, i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := .group (sig := [[i32, i32, i32, i32, i32, i32, i32]])
    (fun _Js => Blocks.cons k8 Blocks.nil) (fun Js8 =>
    .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var p1.snd.fst, Arg.imm 4, ())) fun c4 =>
    .jnz (Arg.var c4.fst)
      (.group (sig := [[i32, i32, i32, i32, i32, i32]]) (fun _Js => Blocks.cons (fun r =>
        .jump Js8.fst (Arg.var r.fst, Arg.var r.snd.fst, Arg.var st.snd.snd.fst,
          Arg.var r.snd.snd.fst, Arg.var r.snd.snd.snd.fst, Arg.var r.snd.snd.snd.snd.fst,
          Arg.var r.snd.snd.snd.snd.snd.fst, ())) Blocks.nil) (fun JsM4 =>
        .let_ (Op.mk (.zext 32 64) (Arg.var st.snd.fst, ())) fun cz =>
        .let_ (Op.mk (.mul i64) (Arg.var cz.fst, Arg.imm 8, ())) fun coff =>
        .let_ (Op.mk (.add i64) (Arg.var markPtrC, Arg.var coff.fst, ())) fun cptr =>
        .load i64 (Arg.var cptr.fst) fun mk =>
        .let_ (Op.mk (.and i64) (Arg.var mk, Arg.imm 4294967295, ())) fun mklo =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var mklo.fst, Arg.var stampBv, ()))
          fun cHit => .jnz (Arg.var cHit.fst)
          (.jump JsM4.fst (Arg.imm 1, Arg.var st.snd.fst, Arg.imm 1, Arg.var st.snd.fst,
            Arg.imm 0, Arg.imm 0, ()))
          (lratNodeAddrExpr in0Ptr certPtr ph ch st.snd.fst fun cAddr =>
            .group (sig := [[i32, i32, i32]]) (fun _Js => Blocks.cons (fun q =>
              .jump JsM4.fst (Arg.var st.fst, Arg.var q.fst, Arg.var st.snd.snd.snd.fst,
                Arg.var q.snd.fst, Arg.imm 1, Arg.var q.snd.snd.fst, ())) Blocks.nil)
              (fun Js4 =>
                .let_ (Op.mk (.add i64) (Arg.var cAddr.fst, Arg.imm 8, ())) fun pOp =>
                .load i32 (Arg.var pOp.fst) fun cop =>
                .let_ (Op.mk (.shl i32) (Arg.imm 2, Arg.imm 16, ())) fun s2 =>
                .let_ (Op.mk (.or i32) (Arg.imm 10, Arg.var s2.fst, ())) fun opO2 =>
                .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var cop, Arg.var opO2.fst, ()))
                  fun cO2 => .jnz (Arg.var cO2.fst)
                  (.load i32 (Arg.var cAddr.fst) fun ca0 =>
                   .let_ (Op.mk (.add i64) (Arg.var cAddr.fst, Arg.imm 4, ())) fun pA1 =>
                   .load i32 (Arg.var pA1.fst) fun ca1 =>
                   .jump Js4.fst (Arg.var ca1, Arg.var ca0, Arg.imm 0, ()))
                  (.jump Js4.fst (Arg.var st.snd.fst, Arg.var st.snd.fst, Arg.imm 1, ()))))))
      (.group (sig := [[i32, i32, i32, i32, i32]]) (fun _Js => Blocks.cons (fun q =>
        .jump Js8.fst (Arg.var q.fst, Arg.var st.snd.fst, Arg.var q.snd.fst,
          Arg.var q.snd.snd.fst, Arg.var q.snd.snd.snd.fst,
          Arg.var q.snd.snd.snd.snd.fst, Arg.imm 0, ())) Blocks.nil) (fun JsStep =>
        .let_ (Op.mk (.cmp .uge i32 .bool (by decide))
          (Arg.var st.snd.snd.fst, Arg.var nCh.fst, ())) fun cGe => .jnz (Arg.var cGe.fst)
          (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun re =>
            .jump JsStep.fst (Arg.var re.fst, Arg.var st.snd.snd.fst, Arg.imm 1,
              Arg.var st.snd.fst, Arg.imm 0, ())) Blocks.nil) (fun Js3 =>
            .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var p1.snd.fst, Arg.imm 3, ()))
              fun c3 => .jnz (Arg.var c3.fst) (.jump Js3.fst (Arg.imm 1, ()))
              (.jump Js3.fst (Arg.var st.fst, ()))))
          (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun chk =>
            .let_ (Op.mk (.add i32) (Arg.var st.snd.snd.fst, Arg.imm 1, ())) fun k1 =>
            .jump JsStep.fst (Arg.var st.fst, Arg.var k1.fst,
              Arg.var st.snd.snd.snd.fst, Arg.var chk.fst, Arg.imm 1, ())) Blocks.nil)
           (fun JsChk =>
            .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var p1.snd.fst, Arg.imm 1, ()))
              fun c1 => .jnz (Arg.var c1.fst)
              (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun ch1 =>
                .jump JsChk.fst (Arg.var ch1.fst, ())) Blocks.nil) (fun JsA =>
                .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                  (Arg.var st.snd.snd.fst, Arg.imm 0, ())) fun c0 =>
                .jnz (Arg.var c0.fst) (.jump JsA.fst (Arg.var p1.snd.snd.fst, ()))
                  (.jump JsA.fst (Arg.var p1.snd.snd.snd.fst, ()))))
              (.let_ (Op.mk (.zext 32 64) (Arg.var p1.snd.snd.fst, ())) fun za0 =>
               .let_ (Op.mk (.zext 32 64) (Arg.var st.snd.snd.fst, ())) fun zk =>
               .let_ (Op.mk (.add i64) (Arg.var za0.fst, Arg.var zk.fst, ())) fun idx =>
               .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
                 (Arg.var pBase.fst, Arg.var idx.fst, ()) fun pc =>
               .jump JsChk.fst (Arg.var pc.fst, ())))))))
private theorem lrat_wp_node_addr_join {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tidBv : BitVec 32} (htid : tidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ addr : BitVec 64, addr = rawNodeAddr in0Ptr certPtr in0 cert tidBv.toNat →
      wp Γ Q X (k (addr, ())) m) :
    let ph := probHdrAt in0; let ch := certHdrAt cert
    wp Γ Q X (lratNodeAddrExpr in0Ptr certPtr ph ch tidBv k) m := by
  intro ph ch; have hinv := rawDagCtx_inv hctx; have hph : p.header = ph.toWire := hinv.2.2.1
  have hch : c.header = ch.toWire := hinv.2.2.2.1
  let pBase := in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts +
    BitVec.setWidth 64 ph.n_syms) <<< (OfNat.ofNat 4 : Nat)
  let cBase := certPtr + 64#64 + (BitVec.setWidth 64 ch.n_sorts_x +
    BitVec.setWidth 64 ch.n_syms_x) <<< (OfNat.ofNat 4 : Nat)
  have hpB : pBase = in0Ptr + 64#64 +
      BitVec.ofNat 64 (16 * (p.header.nSorts.toNat + p.header.nSyms.toNat)) := by
    dsimp only [pBase]; rw [hph, lrat_hdr_shl16]; rfl
  have hcB : cBase = certPtr + 64#64 +
      BitVec.ofNat 64 (16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat)) := by
    dsimp only [cBase]; rw [hch, lrat_hdr_shl16]; rfl
  have hEq := lrat_node_addr_eq hctx htid pBase cBase hpB hcB
  have hpn : BitVec.setWidth 64 ph.n_nodes = BitVec.ofNat 64 p.header.nNodes.toNat := by
    rw [hph, lrat_setWidth64_eq]; rfl
  have hzt : BitVec.setWidth 64 tidBv = BitVec.ofNat 64 tidBv.toNat := lrat_setWidth64_eq tidBv
  refine wp_join_same (fun a => a.fst = rawNodeAddr in0Ptr certPtr in0 cert tidBv.toNat)
    (fun _ a ha => hk a.fst ha) (fun Js hJs => ?_)
  c0_hsplit_nobound
  · c0fg; have hlt : BitVec.ofNat 64 tidBv.toNat < BitVec.ofNat 64 p.header.nNodes.toNat := by
      rw [BitVec.lt_def, bv64_ofNat_toNat_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        bv64_ofNat_toNat_of_lt (Nat.lt_trans p.header.nNodes.toNat_lt (by decide))]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans ph.n_nodes.isLt (by decide))] at hc
      exact (congrArg (fun h => h.nNodes.toNat) hph) ▸ hc
    apply hJs; dsimp only [Arg.val]; rw [← hEq]; simp only [hlt, ↓reduceIte, hzt]; rfl
  · c0fg; have hnlt : ¬ BitVec.ofNat 64 tidBv.toNat < BitVec.ofNat 64 p.header.nNodes.toNat := by
      rw [BitVec.lt_def, bv64_ofNat_toNat_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        bv64_ofNat_toNat_of_lt (Nat.lt_trans p.header.nNodes.toNat_lt (by decide))]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans ph.n_nodes.isLt (by decide))] at hc
      exact (congrArg (fun h => h.nNodes.toNat) hph) ▸ hc
    apply hJs; dsimp only [Arg.val]; rw [← hEq]; simp only [hnlt, ↓reduceIte, hzt, hpn]; rfl
private theorem lrat_wp_pool_base_join {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {p : Prob}
    {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcf : RawCertFramed cert) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    {tidBv : BitVec 32} (htid : tidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hmCert : (bytes certPtr cert ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ base : BitVec 64,
      base = rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ tidBv.toNat))
        in0Ptr certPtr in0 cert → wp Γ Q X (k (base, ())) m) :
    let ph := probHdrAt in0; let ch := certHdrAt cert
    wp Γ Q X (lratPoolBaseExpr in0Ptr certPtr ph ch tidBv k) m := by
  intro ph ch; have hinv := rawDagCtx_inv hctx; have hph : p.header = ph.toWire := hinv.2.2.1
  have hch : c.header = ch.toWire := hinv.2.2.2.1
  let pBase := in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts +
    BitVec.setWidth 64 ph.n_syms) <<< (OfNat.ofNat 4 : Nat)
  let cBase := certPtr + 64#64 + (BitVec.setWidth 64 ch.n_sorts_x +
    BitVec.setWidth 64 ch.n_syms_x) <<< (OfNat.ofNat 4 : Nat)
  have hpB : pBase = in0Ptr + 64#64 +
      BitVec.ofNat 64 (16 * (p.header.nSorts.toNat + p.header.nSyms.toNat)) := by
    dsimp only [pBase]; rw [hph, lrat_hdr_shl16]; rfl
  have hcB : cBase = certPtr + 64#64 +
      BitVec.ofNat 64 (16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat)) := by
    dsimp only [cBase]; rw [hch, lrat_hdr_shl16]; rfl
  have hEq := lrat_pool_base_eq hctx tidBv.toNat htid pBase cBase hpB hcB
  have hpn : BitVec.setWidth 64 ph.n_nodes = BitVec.ofNat 64 p.header.nNodes.toNat := by
    rw [hph, lrat_setWidth64_eq]; rfl
  have hcn : BitVec.setWidth 64 ch.n_nodes_x = BitVec.ofNat 64 c.header.nNodesX.toNat := by
    rw [hch, lrat_setWidth64_eq]; rfl
  have hzt : BitVec.setWidth 64 tidBv = BitVec.ofNat 64 tidBv.toNat := lrat_setWidth64_eq tidBv
  refine wp_join_same (fun a =>
      a.fst = rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ tidBv.toNat))
        in0Ptr certPtr in0 cert) (fun _ a ha => hk a.fst ha) (fun Js hJs => ?_)
  c0_hsplit_nobound
  · c0fg; have hlt : BitVec.ofNat 64 tidBv.toNat < BitVec.ofNat 64 p.header.nNodes.toNat := by
      rw [BitVec.lt_def, bv64_ofNat_toNat_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        bv64_ofNat_toNat_of_lt (Nat.lt_trans p.header.nNodes.toNat_lt (by decide))]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans ph.n_nodes.isLt (by decide))] at hc
      exact (congrArg (fun h => h.nNodes.toNat) hph) ▸ hc
    apply hJs; dsimp only [Arg.val]; rw [← hEq]; simp only [hlt, ↓reduceIte, hpn]; rfl
  · have hnlt : ¬ BitVec.ofNat 64 tidBv.toNat < BitVec.ofNat 64 p.header.nNodes.toNat := by
      rw [BitVec.lt_def, bv64_ofNat_toNat_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        bv64_ofNat_toNat_of_lt (Nat.lt_trans p.header.nNodes.toNat_lt (by decide))]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans tidBv.isLt (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans ph.n_nodes.isLt (by decide))] at hc
      exact (congrArg (fun h => h.nNodes.toNat) hph) ▸ hc
    have hmCh := bytes_focus_certHdr hcf.1 (lrat_len_le64 hcertFit) hmCert
    c0fg; refine wp_load_bytes_off 16 rfl (by decide) hmCh (congrArg (_ + ·) rfl)
      (by rw [ch.toBytes_length]; decide) (by rw [ch.toBytes_length]; decide)
      ch.slice_n_nodes_x ?_
    c0fg; apply hJs; dsimp only [Arg.val]; rw [← hEq]; simp only [hnlt, ↓reduceIte, hcn]; rfl
private theorem wp_lrat_chk_hit_join {Γ : Env} {Q : Post [i64]} {X : XPost} {mSt : Mem 64}
    {wfMode : WfMode} {in0Ptr certPtr markPtr markPtrC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    {litMap : Array LitMapEntry} {lits : List (Literal Nat)}
    {markWs : List (BitVec 64)} {stamp : Nat}
    {stampBv : BitVec 64} {ph : CpcProbHdr} {ch : CpcCertHdr}
    {Rmark Rbuf : Mem 64 → Prop} {chkBv : Val i32}
    {kHit : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hphEq : ph = probHdrAt in0) (hchEq : ch = certHdrAt cert)
    (hnodeBoundEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (hmarkPtrEq : markPtrC = markPtr)
    (hmarkL : markWs.length = (⟨p, c⟩ : DagView).nNodes)
    (hmarkOk : MarkStampOk ⟨p, c⟩ litMap lits markWs stamp)
    (hstampBv : stampBv = BitVec.ofNat 64 stamp)
    (hchkLt : chkBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hmMark : (array (t := i64) markPtr markWs ⋆ Rmark) mSt)
    (hmBufs : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) mSt)
    (hkHit : ∀ hit : BitVec 64, (hit = 0#64 ∨ hit = 1#64) →
      (hit = 1#64 → DagLitInDimacsClause ⟨p, c⟩ litMap lits chkBv.toNat) →
      wp Γ Q X (kHit (hit, ())) mSt) :
    wp Γ Q X (lratChkHitExpr in0Ptr certPtr markPtrC ph ch stampBv chkBv kHit) mSt := by
  let d : DagView := ⟨p, c⟩; have hmMark' : (array (t := i64) markPtrC markWs ⋆ Rmark) mSt := by
    rw [hmarkPtrEq]; exact hmMark
  subst hphEq hchEq; refine wp_join_same (fun hit => (hit.fst = 0#64 ∨ hit.fst = 1#64) ∧
      (hit.fst = 1#64 → DagLitInDimacsClause d litMap lits chkBv.toNat))
    (fun _ hit hhit => hkHit hit.fst hhit.1 hhit.2) (fun JsHit hJsHit => ?_)
  c0fg; refine lrat_wp_load_array_u64 markPtrC chkBv.toNat (by rw [hmarkL]; exact hchkLt) hmMark'
    (by dsimp [Arg.val]; rw [lrat_mark_idx_mul8]) ?_
  c0_hsplit_nobound
  · have hgd : (markWs.getD chkBv.toNat 0#64 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp := by
      rw [lrat_getD_eq (by rw [hmarkL]; exact hchkLt), ← hstampBv]; exact hc
    exact hJsHit (1#64, ()) ⟨Or.inr rfl, fun _ => lrat_dagLitInClause_of_posMark hmarkOk hchkLt hgd⟩
  · refine lrat_wp_node_addr_join hctx hchkLt fun xAddr hxAddr => ?_
    obtain ⟨Rxnode, hmXnode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hchkLt) hmBufs
    let xraw := rawNodeRec in0 cert chkBv.toNat
    have hmXN : (bytes xAddr xraw.toBytes ⋆ Rxnode) mSt := by rw [hxAddr]; exact hmXnode
    let hitP (r : Tup Val [i64]) : Prop := (r.fst = 0#64 ∨ r.fst = 1#64) ∧
      (r.fst = 1#64 → DagLitInDimacsClause d litMap lits chkBv.toNat)
    refine wp_join_same hitP (fun _ r hr => by c0fg; exact hJsHit r hr) (fun JsX hJsX => ?_)
    c0fg; refine wp_ld_nr_opar hmXN (congrArg (_ + ·) rfl) ?_
    c0_hsplit_nobound
    rotate_left; · c0fg; exact hJsX (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
    rcases lrat_subUnwrapNot?_of_rec hctx hchkLt hc with
      ⟨xnr, hxnr, ha0Raw, hop, har, _, hne, ha0Tot⟩
    have ha0Idx : xnr.a0.toNat < markWs.length := by rw [hmarkL]; exact ha0Tot
    refine wp_join_same hitP (fun _ r hr => by c0fg; exact hJsX r hr) (fun JsNeg hJsNeg => ?_)
    refine wp_ld_nr_a0 hmXN rfl ?_; c0fg
    refine lrat_wp_load_array_u64 markPtrC xnr.a0.toNat ha0Idx hmMark'
      (by dsimp [Arg.val]; rw [ha0Raw, lrat_mark_idx_mul8, UInt32.toNat_toBitVec]) ?_
    c0_hsplit_nobound
    rotate_left; · c0fg; exact hJsNeg (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
    c0fg; have hgd : (markWs.getD xnr.a0.toNat 0#64 >>> 32) = BitVec.ofNat 64 stamp := by
      rw [lrat_getD_eq ha0Idx, hc, hstampBv]
    have hunw : subUnwrapNot? d chkBv.toNat = some xnr.a0 := by
      dsimp only [d, subUnwrapNot?]; rw [hxnr]; dsimp only
      rw [show (xnr.ar == .inline1 && xnr.op == NodeOp.not.toUInt16) = true by
        rw [hop, har]; decide]; rfl
    exact hJsNeg (1#64, ()) ⟨Or.inr rfl, fun _ =>
      lrat_dagLitInClause_of_negMark hmarkOk ha0Tot hunw hne hgd⟩
private def LratModeStepPred (d : DagView) (litMap : Array LitMapEntry)
    (lits : List (Literal Nat)) (ftidBv : Val i32)
    (p1 : Tup Val [i32, i32, i32, i32]) (nr : NodeRec)
    (p8 : Tup Val [i32, i32, i32, i32, i32, i32, i32]) : Prop :=
  let (ent8, cur8, k8, done8, chk8, haveChk8, lastCh8, ()) := p8; (ent8 = 0#32 ∨ ent8 = 1#32) ∧
  (ent8 = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧ cur8.toNat < d.nNodes ∧
  (haveChk8 = 0#32 ∨ haveChk8 = 1#32) ∧ (done8 = 0#32 ∨ done8 = 1#32) ∧
  (haveChk8 = 1#32 ↔ done8 = 0#32) ∧ (lastCh8 = 0#32 ∨ lastCh8 = 1#32) ∧
  (haveChk8 = 1#32 → chk8.toNat < d.nNodes) ∧ (p1.snd.fst = 1#32 → k8.toNat ≤ 2 ∧
    (haveChk8 = 1#32 → chk8 = nr.a0.toBitVec ∨ chk8 = nr.a1.toBitVec)) ∧
  (p1.snd.fst = 2#32 → k8.toNat ≤ nr.a1.toNat ∧ (haveChk8 = 1#32 → ∃ j < nr.a1.toNat,
      ∃ hj : nr.a0.toNat + j < (d.poolForNode ftidBv.toNat).size,
      chk8 = ((d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]'hj).toBitVec)) ∧
  (p1.snd.fst = 3#32 → lastCh8 = 0#32 ∧ k8.toNat ≤ nr.a1.toNat ∧
    (haveChk8 = 1#32 → DagLitInDimacsClause d litMap lits chk8.toNat →
      ∀ j < k8.toNat, ∃ dj, (d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]? = some dj ∧
        dj.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dj.toNat)) ∧
  (p1.snd.fst = 4#32 → haveChk8 = 1#32 → DagLitInDimacsClause d litMap lits chk8.toNat →
      (lastCh8 = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
      (lastCh8 = 0#32 → DagFormulaEntailsClause d litMap lits cur8.toNat →
        DagFormulaEntailsClause d litMap lits ftidBv.toNat))
private theorem wp_lrat_mode_step {Γ : Env} {Q : Post [i64]} {X : XPost} {mSt : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr markPtr markPtrC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    {litMap : Array LitMapEntry} {lits : List (Literal Nat)}
    {markWs : List (BitVec 64)} {stamp : Nat} {stampBv : BitVec 64}
    {ph : CpcProbHdr} {ch : CpcCertHdr} {Rmark Rbuf : Mem 64 → Prop}
    {p1 : Tup Val [i32, i32, i32, i32]} {pBase : Tup Val [i64]}
    {nCh : Tup Val [i32]} {ftidBv : Val i32} {nr : NodeRec}
    {st : Tup Val [i32, i32, i32, i32, i64]}
    {k8 : Tup Val [i32, i32, i32, i32, i32, i32, i32] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hphEq : ph = probHdrAt in0) (hchEq : ch = certHdrAt cert)
    (hnodeBoundEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (hmarkPtrEq : markPtrC = markPtr)
    (hmarkL : markWs.length = (⟨p, c⟩ : DagView).nNodes)
    (hmarkOk : MarkStampOk ⟨p, c⟩ litMap lits markWs stamp)
    (hstampBv : stampBv = BitVec.ofNat 64 stamp)
    (hftLt : ftidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? ftidBv.toNat = some nr)
    (ha0 : p1.snd.snd.fst = nr.a0.toBitVec) (ha1 : p1.snd.snd.snd.fst = nr.a1.toBitVec)
    (hmodeC :
      (p1.snd.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2 ∧ nCh.fst = 2#32) ∨
      (p1.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled ∧
        nCh.fst = nr.a1.toBitVec) ∨
      (p1.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled ∧
        nCh.fst = nr.a1.toBitVec) ∨
      (p1.snd.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2 ∧
        nCh.fst = nr.a1.toBitVec))
    (hBs : pBase.fst = rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ ftidBv.toNat))
      in0Ptr certPtr in0 cert)
    (hmMark : (array (t := i64) markPtr markWs ⋆ Rmark) mSt)
    (hmBufs : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) mSt)
    (hdone0 : st.snd.snd.snd.fst = 0#32)
    (hent01 : st.fst = 0#32 ∨ st.fst = 1#32)
    (hentOk : st.fst = 1#32 → DagFormulaEntailsClause ⟨p, c⟩ litMap lits ftidBv.toNat)
    (hcurLt : st.snd.fst.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hM1 : p1.snd.fst = 1#32 → st.snd.snd.fst.toNat ≤ 2)
    (hM2 : p1.snd.fst = 2#32 → st.snd.snd.fst.toNat ≤ nr.a1.toNat)
    (hM3 : p1.snd.fst = 3#32 → st.snd.snd.fst.toNat ≤ nr.a1.toNat ∧ ∀ j < st.snd.snd.fst.toNat,
        ∃ dj, ((⟨p, c⟩ : DagView).poolForNode ftidBv.toNat)[nr.a0.toNat + j]? = some dj ∧
          dj.toNat < (⟨p, c⟩ : DagView).nNodes ∧ DagLitInDimacsClause ⟨p, c⟩ litMap lits dj.toNat)
    (hM4 : p1.snd.fst = 4#32 → DagFormulaEntailsClause ⟨p, c⟩ litMap lits st.snd.fst.toNat →
      DagFormulaEntailsClause ⟨p, c⟩ litMap lits ftidBv.toNat)
    (hk8 : ∀ p8, LratModeStepPred ⟨p, c⟩ litMap lits ftidBv p1 nr p8 → wp Γ Q X (k8 p8) mSt) :
    wp Γ Q X (lratModeStepExpr in0Ptr certPtr markPtrC ph ch stampBv p1 pBase nCh st k8) mSt := by
  let d : DagView := ⟨p, c⟩; rcases st with ⟨ent, cur, k, done, bud, _⟩
  dsimp only at hdone0 hent01 hentOk hcurLt hM1 hM2 hM3 hM4
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hftLt hnr; dsimp only at hnb
  have hInl2B := hnb.2.2.2.2.2.2.2.2.2.2.2.2.1; have hPoolB := hnb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmMark' : (array (t := i64) markPtrC markWs ⋆ Rmark) mSt := by rw [hmarkPtrEq]; exact hmMark
  subst hphEq hchEq; refine wp_join_same (LratModeStepPred d litMap lits ftidBv p1 nr)
    (fun _ p8 hp8 => hk8 p8 hp8) (fun Js8 hJs8 => ?_)
  c0_hsplit_nobound
  · have hm4 : p1.snd.fst = 4#32 := hc
    let m4P (r : Tup Val [i32, i32, i32, i32, i32, i32]) : Prop := (r.fst = 0#32 ∨ r.fst = 1#32) ∧
      (r.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
      r.snd.fst.toNat < d.nNodes ∧
      (r.snd.snd.snd.snd.fst = 0#32 ∨ r.snd.snd.snd.snd.fst = 1#32) ∧
      (r.snd.snd.fst = 0#32 ∨ r.snd.snd.fst = 1#32) ∧
      (r.snd.snd.snd.snd.fst = 1#32 ↔ r.snd.snd.fst = 0#32) ∧
      (r.snd.snd.snd.snd.snd.fst = 0#32 ∨ r.snd.snd.snd.snd.snd.fst = 1#32) ∧
      (r.snd.snd.snd.snd.fst = 1#32 → r.snd.snd.snd.fst.toNat < d.nNodes) ∧
      (r.snd.snd.snd.snd.fst = 1#32 → DagLitInDimacsClause d litMap lits r.snd.snd.snd.fst.toNat →
        (r.snd.snd.snd.snd.snd.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
        (r.snd.snd.snd.snd.snd.fst = 0#32 →
          DagFormulaEntailsClause d litMap lits r.snd.fst.toNat →
          DagFormulaEntailsClause d litMap lits ftidBv.toNat))
    refine wp_join_same m4P (fun _ r hr => by
      c0fg; refine hJs8 (r.fst, r.snd.fst, k, r.snd.snd.fst, r.snd.snd.snd.fst,
        r.snd.snd.snd.snd.fst, r.snd.snd.snd.snd.snd.fst, ())
        ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.1, fun h => absurd (hm4 ▸ h) (by decide),
          fun h => absurd (hm4 ▸ h) (by decide), fun h => absurd (hm4 ▸ h) (by decide),
          fun _ => hr.2.2.2.2.2.2.2.2⟩) (fun JsM4 hJsM4 => ?_)
    c0fg; refine lrat_wp_load_array_u64 markPtrC cur.toNat (by rw [hmarkL]; exact hcurLt) hmMark'
      (by dsimp [Arg.val]; rw [lrat_mark_idx_mul8]) ?_
    c0_hsplit_nobound
    · have hgd : (markWs.getD cur.toNat 0#64 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp := by
        rw [lrat_getD_eq (by rw [hmarkL]; exact hcurLt), ← hstampBv]; exact hc
      have hlitCur : DagLitInDimacsClause d litMap lits cur.toNat :=
        lrat_dagLitInClause_of_posMark hmarkOk hcurLt hgd
      c0fg; exact hJsM4 (1#32, cur, 1#32, cur, 0#32, 0#32, ())
        ⟨Or.inr rfl, fun _ => hM4 hm4 (.lit hcurLt hlitCur), hcurLt, Or.inl rfl, Or.inr rfl,
          ⟨fun h => absurd h lrat_0ne1, fun h => absurd h lrat_1ne0⟩, Or.inl rfl,
          fun h => absurd h lrat_0ne1, fun h => absurd h lrat_0ne1⟩
    · refine lrat_wp_node_addr_join hctx hcurLt fun cAddr hcAddr => ?_
      obtain ⟨cnr, hcnr⟩ := lrat_nodeRec?_some_of_lt hcurLt
      have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcurLt hcnr; dsimp only at hcnb
      have hca0Eq : (rawNodeRec in0 cert cur.toNat).a0 = cnr.a0.toBitVec := hcnb.2.2.2.2.1
      have hca1Eq : (rawNodeRec in0 cert cur.toNat).a1 = cnr.a1.toBitVec := hcnb.2.2.2.2.2.1
      have hcopEq : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 65535#32) =
        BitVec.ofNat 32 cnr.op.toNat := hcnb.2.2.2.2.2.2.2.1
      have hcarEq : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) =
        BitVec.ofNat 32 cnr.ar.toUInt16.toNat := hcnb.2.2.2.2.2.2.2.2.1
      have hcInl2B := hcnb.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨Rcnode, hmCnode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt) hmBufs
      let craw := rawNodeRec in0 cert cur.toNat
      have hmCN : (bytes cAddr craw.toBytes ⋆ Rcnode) mSt := by rw [hcAddr]; exact hmCnode
      refine wp_join_same (fun q => q.fst.toNat < d.nNodes ∧ q.snd.fst.toNat < d.nNodes ∧
          (q.snd.snd.fst = 0#32 ∨ q.snd.snd.fst = 1#32) ∧
          (DagLitInDimacsClause d litMap lits q.snd.fst.toNat →
            (q.snd.snd.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
            (q.snd.snd.fst = 0#32 → DagFormulaEntailsClause d litMap lits q.fst.toNat →
              DagFormulaEntailsClause d litMap lits ftidBv.toNat))) (fun _ q hq => by
          c0fg; refine hJsM4 (ent, q.fst, done, q.snd.fst, 1#32, q.snd.snd.fst, ())
            ⟨hent01, hentOk, hq.1, Or.inr rfl, Or.inl hdone0, ⟨fun _ => hdone0, fun _ => rfl⟩,
              hq.2.2.1, fun _ => hq.2.1, fun _ => hq.2.2.2⟩) (fun Js4 hJs4 => ?_)
      c0fg; refine wp_ld_nr_opar hmCN (congrArg (_ + ·) rfl) ?_
      c0_hsplit_nobound; rotate_left
      · c0fg; exact hJs4 (cur, cur, 1#32, ()) ⟨hcurLt, hcurLt, Or.inr rfl, fun hLit =>
          ⟨fun _ => hM4 hm4 (.lit hcurLt hLit), fun h => absurd h lrat_1ne0⟩⟩
      obtain ⟨hcopOr, hcar2⟩ := lrat_opAr_of_eq hcopEq hcarEq hc .or .inline2
      have hcChB : cnr.a0.toNat < cur.toNat ∧ cnr.a1.toNat < cur.toNat := by
        rcases hcInl2B hcar2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
        · exact absurd (hcopOr ▸ hdt) (by decide)
        · exact ⟨h0, h1⟩
      have hca0Lt := Nat.lt_trans hcChB.1 hcurLt; have hca1Lt := Nat.lt_trans hcChB.2 hcurLt
      refine wp_ld_nr_a0 hmCN rfl (hca0Eq ▸ ?_); c0fg
      refine wp_ld_nr_a1 hmCN (congrArg (_ + ·) rfl) (hca1Eq ▸ ?_); c0fg
      exact hJs4 (cnr.a1.toBitVec, cnr.a0.toBitVec, 0#32, ()) ⟨hca1Lt, hca0Lt, Or.inl rfl,
        fun hLit => ⟨fun h => absurd h lrat_0ne1, fun _ hA1 =>
          hM4 hm4 (.orInline2 hcurLt hcnr hcopOr hcar2 hca0Lt hLit hA1)⟩⟩
  · have hmNe4 : p1.snd.fst ≠ 4#32 := hc
    let stP (q : Tup Val [i32, i32, i32, i32, i32]) : Prop := (q.fst = 0#32 ∨ q.fst = 1#32) ∧
      (q.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
      (q.snd.snd.snd.snd.fst = 0#32 ∨ q.snd.snd.snd.snd.fst = 1#32) ∧
      (q.snd.snd.fst = 0#32 ∨ q.snd.snd.fst = 1#32) ∧
      (q.snd.snd.snd.snd.fst = 1#32 ↔ q.snd.snd.fst = 0#32) ∧
      (q.snd.snd.snd.snd.fst = 1#32 → q.snd.snd.snd.fst.toNat < d.nNodes) ∧
      (p1.snd.fst = 1#32 → q.snd.fst.toNat ≤ 2 ∧ (q.snd.snd.snd.snd.fst = 1#32 →
          q.snd.snd.snd.fst = nr.a0.toBitVec ∨ q.snd.snd.snd.fst = nr.a1.toBitVec)) ∧
      (p1.snd.fst = 2#32 → q.snd.fst.toNat ≤ nr.a1.toNat ∧
        (q.snd.snd.snd.snd.fst = 1#32 → ∃ j < nr.a1.toNat,
          ∃ hj : nr.a0.toNat + j < (d.poolForNode ftidBv.toNat).size,
          q.snd.snd.snd.fst = ((d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]'hj).toBitVec)) ∧
      (p1.snd.fst = 3#32 → q.snd.fst.toNat ≤ nr.a1.toNat ∧
        (q.snd.snd.snd.snd.fst = 1#32 → DagLitInDimacsClause d litMap lits q.snd.snd.snd.fst.toNat →
          ∀ j < q.snd.fst.toNat, ∃ dj, (d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]? = some dj ∧
            dj.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dj.toNat))
    refine wp_join_same stP (fun _ q hq => by
        c0fg; refine hJs8 (q.fst, cur, q.snd.fst, q.snd.snd.fst, q.snd.snd.snd.fst,
            q.snd.snd.snd.snd.fst, 0#32, ())
          ⟨hq.1, hq.2.1, hcurLt, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, Or.inl rfl, hq.2.2.2.2.2.1,
            hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1,
            fun hm => ⟨rfl, hq.2.2.2.2.2.2.2.2 hm⟩, fun hm => absurd hm hmNe4⟩)
      (fun JsStep hJsStep => ?_)
    c0_hsplit_nobound
    · have hkGe : nCh.fst.toNat ≤ k.toNat := hc
      refine wp_join_same (fun re => (re.fst = 0#32 ∨ re.fst = 1#32) ∧
          (re.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat))
        (fun _ re hre => by
          c0fg; refine hJsStep (re.fst, k, 1#32, cur, 0#32, ())
            ⟨hre.1, hre.2, Or.inl rfl, Or.inr rfl,
              ⟨fun h => absurd h lrat_0ne1, fun h => absurd h lrat_1ne0⟩,
              fun h => absurd h lrat_0ne1,
              fun hm => ⟨hM1 hm, fun h => absurd h lrat_0ne1⟩,
              fun hm => ⟨hM2 hm, fun h => absurd h lrat_0ne1⟩,
              fun hm => ⟨(hM3 hm).1, fun h => absurd h lrat_0ne1⟩⟩) (fun Js3 hJs3 => ?_)
      c0_hsplit_nobound; rotate_left; · c0fg; exact hJs3 (ent, ()) ⟨hent01, hentOk⟩
      have hm3 : p1.snd.fst = 3#32 := hc; c0fg; refine hJs3 (1#32, ()) ⟨Or.inr rfl, fun _ => ?_⟩
      rcases hmodeC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hop, har, hnch⟩ | ⟨h, _⟩ <;>
        try exact absurd (hm3 ▸ h) (by decide)
      rw [hnch] at hkGe; have hkEq : k.toNat = nr.a1.toNat := by
        have hle := (hM3 hm3).1; change nr.a1.toBitVec.toNat ≤ k.toNat at hkGe
        rw [UInt32.toNat_toBitVec] at hkGe; exact Nat.le_antisymm hle hkGe
      exact .orPooled hftLt hnr hop har (fun j hj => (hM3 hm3).2 j (hkEq ▸ hj))
    · have hkLt : k.toNat < nCh.fst.toNat := Nat.lt_of_not_ge hc
      have hk1Lt32 : k.toNat + 1 < 2 ^ 32 := by
        rcases hmodeC with ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ | ⟨hm, _⟩
        · rw [hn] at hkLt; exact Nat.lt_trans (Nat.add_lt_add_right hkLt 1) (by decide)
        · rw [hn] at hkLt; exact Nat.lt_of_le_of_lt hkLt nr.a1.toNat_lt
        · rw [hn] at hkLt; exact Nat.lt_of_le_of_lt hkLt nr.a1.toNat_lt
        · exact absurd hm hmNe4
      have hk1Val : (k + 1#32).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hk1Lt32]
      refine wp_join_same (fun chk => chk.fst.toNat < d.nNodes ∧
          (p1.snd.fst = 1#32 → (k + 1#32).toNat ≤ 2 ∧
            (chk.fst = nr.a0.toBitVec ∨ chk.fst = nr.a1.toBitVec)) ∧
          (p1.snd.fst = 2#32 → (k + 1#32).toNat ≤ nr.a1.toNat ∧
            ∃ j < nr.a1.toNat, ∃ hj : nr.a0.toNat + j < (d.poolForNode ftidBv.toNat).size,
            chk.fst = ((d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]'hj).toBitVec) ∧
          (p1.snd.fst = 3#32 → (k + 1#32).toNat ≤ nr.a1.toNat ∧
            (DagLitInDimacsClause d litMap lits chk.fst.toNat → ∀ j < (k + 1#32).toNat, ∃ dj,
                (d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]? = some dj ∧
                dj.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dj.toNat)))
        (fun _ chk hchk => by
          c0fg; exact hJsStep (ent, k + 1#32, done, chk.fst, 1#32, ())
            ⟨hent01, hentOk, Or.inr rfl, Or.inl hdone0, ⟨fun _ => hdone0, fun _ => rfl⟩,
              fun _ => hchk.1, fun hm => ⟨(hchk.2.1 hm).1, fun _ => (hchk.2.1 hm).2⟩,
              fun hm => ⟨(hchk.2.2.1 hm).1, fun _ => (hchk.2.2.1 hm).2⟩,
              fun hm => ⟨(hchk.2.2.2 hm).1, fun _ => (hchk.2.2.2 hm).2⟩⟩)
        (fun JsChk hJsChk => ?_)
      c0_hsplit_nobound
      · have hm1 : p1.snd.fst = 1#32 := hc
        rcases hmodeC with ⟨_, hopAnd, har2, hnch2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          try exact absurd (hm1 ▸ h) (by decide)
        have hchB : nr.a0.toNat < ftidBv.toNat ∧ nr.a1.toNat < ftidBv.toNat := by
          rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
          · exact absurd (hopAnd ▸ hdt) (by decide)
          · exact ⟨h0, h1⟩
        have ha0Lt := Nat.lt_trans hchB.1 hftLt; have ha1Lt := Nat.lt_trans hchB.2 hftLt
        have hkLt2 : k.toNat < 2 := by rw [hnch2] at hkLt; exact hkLt
        refine wp_join_same (fun ch1 => ch1.fst.toNat < d.nNodes ∧
            (ch1.fst = nr.a0.toBitVec ∨ ch1.fst = nr.a1.toBitVec)) (fun _ ch1 hc1 => by
            c0fg; exact hJsChk ch1 ⟨hc1.1, fun _ => ⟨by rw [hk1Val]; exact hkLt2, hc1.2⟩,
              fun h => absurd (hm1 ▸ h) (by decide), fun h => absurd (hm1 ▸ h) (by decide)⟩)
          (fun JsA hJsA => ?_)
        c0_hsplit_nobound
        · c0fg; exact hJsA (p1.snd.snd.fst, ()) ⟨by rw [ha0]; simpa using ha0Lt, Or.inl ha0⟩
        · c0fg; exact hJsA (p1.snd.snd.snd.fst, ()) ⟨by rw [ha1]; simpa using ha1Lt, Or.inr ha1⟩
      · have hmNe1 : p1.snd.fst ≠ 1#32 := hc
        have hm23 : (p1.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled ∧
            nCh.fst = nr.a1.toBitVec) ∨
          (p1.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled ∧
            nCh.fst = nr.a1.toBitVec) := by
          rcases hmodeC with ⟨hm, _⟩ | h2 | h3 | ⟨hm, _⟩
          · exact absurd hm hmNe1
          · exact Or.inl h2
          · exact Or.inr h3
          · exact absurd hm hmNe4
        rcases (show nr.ar = .pooled ∧ nCh.fst = nr.a1.toBitVec from by
          rcases hm23 with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> exact ⟨h1, h2⟩) with ⟨har, hnch⟩
        have hkLtA1 : k.toNat < nr.a1.toNat := by
          rw [hnch] at hkLt; simpa [UInt32.toNat_toBitVec] using hkLt
        rcases hPoolB har with ⟨hpoolFit, hpoolCases⟩
        change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode ftidBv.toNat).size at hpoolFit
        have hidxLt : nr.a0.toNat + k.toNat < (d.poolForNode ftidBv.toNat).size :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLtA1 _) hpoolFit
        have hpoolCh : ((d.poolForNode ftidBv.toNat)[nr.a0.toNat + k.toNat]'hidxLt).toNat <
            ftidBv.toNat := by
          rcases hpoolCases with ⟨hdt, _, _, _⟩ | ⟨_, _, hch⟩
          · rcases hm23 with ⟨_, hop, _, _⟩ | ⟨_, hop, _, _⟩ <;>
              (rw [hop] at hdt; exact absurd hdt (by decide))
          · exact hch k.toNat hkLtA1 hidxLt
        let ck := (d.poolForNode ftidBv.toNat)[nr.a0.toNat + k.toNat]'hidxLt
        have hckLt : ck.toNat < d.nNodes := Nat.lt_trans hpoolCh hftLt
        have hidxVal : (BitVec.setWidth 64 p1.snd.snd.fst + BitVec.setWidth 64 k).toNat =
            nr.a0.toNat + k.toNat := by
          rw [ha0]; exact lrat_pool_idx_add nr.a0 k
        c0fg; refine lrat_wp_call_pool_elem hRd32 hctx hftLt hidxLt hmBufs
          (by rw [← (rawDagCtx_inv hctx).2.2.1]; exact hBs) hidxVal ?_
        c0fg; refine hJsChk (ck.toBitVec, ()) ⟨by simpa [UInt32.toNat_toBitVec] using hckLt,
          fun hm => absurd hm hmNe1,
          fun _ => ⟨hk1Val ▸ hkLtA1, k.toNat, hkLtA1, hidxLt, rfl⟩,
          fun hm3 => ⟨hk1Val ▸ hkLtA1, fun hLit j hj => by
            rw [hk1Val] at hj; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjLt | rfl
            · exact (hM3 hm3).2 j hjLt
            · refine ⟨ck, Array.getElem?_eq_getElem hidxLt, hckLt, ?_⟩
              simpa [UInt32.toNat_toBitVec] using hLit⟩⟩
private theorem wp_lrat_mode_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mSt : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr markPtr markPtrC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    {litMap : Array LitMapEntry} {lits : List (Literal Nat)}
    {markWs : List (BitVec 64)} {stamp : Nat}
    {stampBv : BitVec 64} {ph : CpcProbHdr} {ch : CpcCertHdr} {totNBv : BitVec 32}
    {Rmark Rbuf : Mem 64 → Prop}
    {JsEx : Tup Cont [[i32]]} {p1 : Tup Val [i32, i32, i32, i32]}
    {pBase : Tup Val [i64]} {nCh : Tup Val [i32]}
    {ftidBv : Val i32} {nr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hphEq : ph = probHdrAt in0) (hchEq : ch = certHdrAt cert)
    (_htotNEq : totNBv = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes)
    (hnodeBoundEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (hmarkPtrEq : markPtrC = markPtr)
    (hmarkL : markWs.length = (⟨p, c⟩ : DagView).nNodes)
    (hmarkOk : MarkStampOk ⟨p, c⟩ litMap lits markWs stamp)
    (hstampBv : stampBv = BitVec.ofNat 64 stamp)
    (hftLt : ftidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hp0 : p1.fst = 0#32) (hnr : (⟨p, c⟩ : DagView).nodeRec? ftidBv.toNat = some nr)
    (ha0 : p1.snd.snd.fst = nr.a0.toBitVec) (ha1 : p1.snd.snd.snd.fst = nr.a1.toBitVec)
    (hmodeC :
      (p1.snd.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2 ∧ nCh.fst = 2#32) ∨
      (p1.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled ∧
        nCh.fst = nr.a1.toBitVec) ∨
      (p1.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled ∧
        nCh.fst = nr.a1.toBitVec) ∨
      (p1.snd.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2 ∧
        nCh.fst = nr.a1.toBitVec))
    (hBs : pBase.fst = rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ ftidBv.toNat))
      in0Ptr certPtr in0 cert) (hmMark : (array (t := i64) markPtr markWs ⋆ Rmark) mSt)
    (hmBufs : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) mSt)
    (hEx : ∀ newEnt : Val i32, (newEnt = 0#32 ∨ newEnt = 1#32) →
      (newEnt = 1#32 → DagFormulaEntailsClause ⟨p, c⟩ litMap lits ftidBv.toNat) →
      JsEx.fst (newEnt, ()) mSt) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (Arg.var p1.snd.snd.snd.fst, ())) fun fa164 =>
      .let_ (Op.mk (.add i64) (Arg.var (BitVec.setWidth 64 totNBv), Arg.var fa164.fst, ()))
        fun s1 => .let_ (Op.mk (.add i64) (Arg.var s1.fst, Arg.imm 2, ())) fun bud0 =>
      .group (sig := [[i32, i32, i32, i32, i64]]) (fun Js => Blocks.cons (fun st =>
        .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
          (Arg.var st.snd.snd.snd.snd.fst, Arg.imm 0, ())) fun cBud => .jnz (Arg.var cBud.fst)
          (.let_ (Op.mk (.cmp .eq i32 .bool (by decide))
            (Arg.var st.snd.snd.snd.fst, Arg.imm 0, ())) fun cDone => .jnz (Arg.var cDone.fst)
             (.let_ (Op.mk (.sub i64) (Arg.var st.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun bud1 =>
              lratModeStepExpr in0Ptr certPtr markPtrC ph ch stampBv p1 pBase nCh st fun p8 =>
                .group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun ed =>
                  .jump Js.fst (Arg.var ed.fst, Arg.var p8.snd.fst, Arg.var p8.snd.snd.fst,
                    Arg.var ed.snd.fst, Arg.var bud1.fst, ())) Blocks.nil) (fun JsED =>
                  .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                    (Arg.var p8.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun cChk =>
                  .jnz (Arg.var cChk.fst) (lratChkHitExpr in0Ptr certPtr markPtrC ph ch stampBv
                      p8.snd.snd.snd.snd.fst fun hit =>
                      .group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun p =>
                        .jump JsED.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                      (fun JsH => .let_ (Op.mk (.cmp .ule i32 .bool (by decide))
                          (Arg.var p1.snd.fst, Arg.imm 2, ())) fun cAnd =>
                        .jnz (Arg.var cAnd.fst)
                          (.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun p =>
                            .jump JsH.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                           (fun JsA => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                              (Arg.var hit.fst, Arg.imm 1, ())) fun c1 =>
                            .jnz (Arg.var c1.fst) (.jump JsA.fst (Arg.imm 1, Arg.imm 1, ()))
                              (.jump JsA.fst (Arg.var p8.fst, Arg.var p8.snd.snd.snd.fst, ()))))
                          (.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun p =>
                            .jump JsH.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                           (fun JsO => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                              (Arg.var hit.fst, Arg.imm 0, ())) fun c0 =>
                            .jnz (Arg.var c0.fst) (.jump JsO.fst (Arg.var p8.fst, Arg.imm 1, ()))
                              (.group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun p =>
                                .jump JsO.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil)
                               (fun JsL => .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                                  (Arg.var p8.snd.snd.snd.snd.snd.snd.fst, Arg.imm 1, ()))
                                  fun cL =>
                                .jnz (Arg.var cL.fst) (.jump JsL.fst (Arg.imm 1, Arg.imm 1, ()))
                                  (.jump JsL.fst (Arg.var p8.fst,
                                    Arg.var p8.snd.snd.snd.fst, ()))))))))
                    (.jump JsED.fst (Arg.var p8.fst, Arg.var p8.snd.snd.snd.fst, ()))))
           (.jump JsEx.fst (Arg.var st.fst, ())))
        (.jump JsEx.fst (Arg.var st.fst, ()))) Blocks.nil)
      (fun Js => .jump Js.fst (Arg.var p1.fst, Arg.var ftidBv, Arg.imm 0, Arg.imm 0,
        Arg.var bud0.fst, ()))) mSt := by
  let d : DagView := ⟨p, c⟩; c0fg; refine wp_loop_inv (ts := [i32, i32, i32, i32, i64])
    (fun q ml => ml = mSt ∧ (q.1 = 0#32 ∨ q.1 = 1#32) ∧
      (q.1 = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧ q.2.1.toNat < d.nNodes ∧
      (q.2.2.2.1 = 0#32 → (p1.snd.fst = 1#32 → q.2.2.1.toNat ≤ 2) ∧
        (p1.snd.fst = 2#32 → q.2.2.1.toNat ≤ nr.a1.toNat) ∧
        (p1.snd.fst = 3#32 → q.2.2.1.toNat ≤ nr.a1.toNat ∧
          ∀ j < q.2.2.1.toNat, ∃ dj, (d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]? = some dj ∧
            dj.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dj.toNat) ∧
        (p1.snd.fst = 4#32 → DagFormulaEntailsClause d litMap lits q.2.1.toNat →
          DagFormulaEntailsClause d litMap lits ftidBv.toNat)))
    (fun q _ => q.2.2.2.2.1.toNat)
    (fun Js hJs => by
      c0fg
      refine hJs _ mSt ⟨rfl, Or.inl hp0, fun h => absurd h (by simp [hp0]), hftLt, fun _ => ?_⟩
      refine ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _,
        fun _ => ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun _ => id⟩)
    (fun Js q ml hInv ih => ?_)
  rcases q with ⟨ent, cur, k, done, bud, ⟨⟩⟩; rcases hInv with ⟨hml, hent01, hentOk, hcurLt, hDone0⟩
  subst ml; c0_hsplit_nobound; rotate_left; · c0fg; exact hEx ent hent01 hentOk
  have hbud1 := lrat_bud_sub1 (hc : 0 < bud.toNat)
  c0_hsplit_nobound; rotate_left; · c0fg; exact hEx ent hent01 hentOk
  have hdone0 : done = 0#32 := hc; rcases hDone0 hdone0 with ⟨hM1, hM2, hM3, hM4⟩; c0fg
  refine wp_lrat_mode_step hRd32 hctx hdag hphEq hchEq hnodeBoundEq hmarkPtrEq hmarkL hmarkOk
    hstampBv hftLt hnr ha0 ha1 ‹(p1.snd.fst = 1#32 ∧ _) ∨ _› hBs hmMark hmBufs hdone0 hent01 hentOk
    hcurLt hM1 hM2 hM3 hM4 ?_
  rintro ⟨ent8, cur8, k8, done8, chk8, haveChk8, lastCh8, _⟩
    ⟨he801, he8Ok, hcur8Lt, hhc01, hd801, hhcIff, hlc01, hchk8Lt, hS1, hS2, hS3, hS4⟩
  let edP (ed : Tup Val [i32, i32]) : Prop := (ed.fst = 0#32 ∨ ed.fst = 1#32) ∧
    (ed.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧ (ed.snd.fst = 0#32 →
      (p1.snd.fst = 1#32 → k8.toNat ≤ 2) ∧ (p1.snd.fst = 2#32 → k8.toNat ≤ nr.a1.toNat) ∧
      (p1.snd.fst = 3#32 → k8.toNat ≤ nr.a1.toNat ∧
        ∀ j < k8.toNat, ∃ dj, (d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]? = some dj ∧
          dj.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dj.toNat) ∧
      (p1.snd.fst = 4#32 → DagFormulaEntailsClause d litMap lits cur8.toNat →
        DagFormulaEntailsClause d litMap lits ftidBv.toNat))
  refine wp_join_same edP (fun _ ed hed => by
      rcases ed with ⟨edE, edD, ⟨⟩⟩; rcases hed with ⟨hed01, hedOk, hedD⟩
      c0fg; exact ih (edE, cur8, k8, edD, bud - 1#64, ()) mSt hbud1
        ⟨rfl, hed01, hedOk, hcur8Lt, hedD⟩) (fun JsED hJsED => ?_)
  c0_hsplit_nobound
  · have hhc1 : haveChk8 = 1#32 := hc
    have hchk8B : chk8.toNat < d.nNodes := hchk8Lt hhc1; have hd80 : done8 = 0#32 := hhcIff.mp hhc1
    refine wp_lrat_chk_hit_join hctx hdag hphEq hchEq hnodeBoundEq hmarkPtrEq hmarkL hmarkOk
      hstampBv hchk8B hmMark hmBufs fun hit hhit01 hhitOk => ?_
    refine wp_join_same edP (fun _ p hp => by c0fg; exact hJsED p hp) (fun JsH hJsH => ?_)
    c0_hsplit_nobound
    · have hm12 : p1.snd.fst = 1#32 ∨ p1.snd.fst = 2#32 := by
        have h : p1.snd.fst.toNat ≤ 2 := hc
        rcases ‹(p1.snd.fst = 1#32 ∧ _) ∨ _› with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr hm
        · rw [hm] at h; exact absurd h (by decide)
        · rw [hm] at h; exact absurd h (by decide)
      refine wp_join_same edP (fun _ p hp => by c0fg; exact hJsH p hp) (fun JsA hJsA => ?_)
      c0_hsplit_nobound
      · c0fg; have hlit := hhitOk hc
        refine hJsA (1#32, 1#32, ()) ⟨Or.inr rfl, fun _ => ?_, fun hd => absurd hd lrat_1ne0⟩
        rcases hm12 with hm1 | hm2
        · rcases ‹(p1.snd.fst = 1#32 ∧ _) ∨ _› with ⟨_, ho, ha, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            try (rw [hm1] at h; exact absurd h (by decide))
          rcases (hS1 hm1).2 hhc1 with h0 | h1
          · rw [h0] at hchk8B hlit
            exact .andInline2Left hftLt hnr ho ha
              (by simpa [UInt32.toNat_toBitVec] using hchk8B)
              (by simpa [UInt32.toNat_toBitVec] using hlit)
          · rw [h1] at hchk8B hlit
            exact .andInline2Right hftLt hnr ho ha
              (by simpa [UInt32.toNat_toBitVec] using hchk8B)
              (by simpa [UInt32.toNat_toBitVec] using hlit)
        · rcases ‹(p1.snd.fst = 1#32 ∧ _) ∨ _› with ⟨h, _⟩ | ⟨_, ho, ha, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
            try (rw [hm2] at h; exact absurd h (by decide))
          rcases (hS2 hm2).2 hhc1 with ⟨j, hj, hjSz, hchkEq⟩
          have hlit' : DagLitInDimacsClause d litMap lits
              ((d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]'hjSz).toNat := by
            rw [hchkEq] at hlit; simpa [UInt32.toNat_toBitVec] using hlit
          have hlt' : ((d.poolForNode ftidBv.toNat)[nr.a0.toNat + j]'hjSz).toNat < d.nNodes := by
            rw [hchkEq] at hchk8B; simpa [UInt32.toNat_toBitVec] using hchk8B
          exact .andPooled hftLt hnr ho ha hj (Array.getElem?_eq_getElem hjSz) hlt' hlit'
      · c0fg; refine hJsA (ent8, done8, ()) ⟨he801, he8Ok, fun _ => ?_⟩
        refine ⟨fun hm => (hS1 hm).1, fun hm => (hS2 hm).1,
          fun hm => by rw [hm] at hm12; rcases hm12 with h | h <;> exact absurd h (by decide),
          fun hm => by rw [hm] at hm12; rcases hm12 with h | h <;> exact absurd h (by decide)⟩
    · have hm34 : p1.snd.fst = 3#32 ∨ p1.snd.fst = 4#32 := by
        have h : ¬ p1.snd.fst.toNat ≤ 2 := hc
        rcases ‹(p1.snd.fst = 1#32 ∧ _) ∨ _› with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at h; exact absurd h (by decide)
        · rw [hm] at h; exact absurd h (by decide)
        · exact Or.inl hm
        · exact Or.inr hm
      refine wp_join_same edP (fun _ p hp => by c0fg; exact hJsH p hp) (fun JsO hJsO => ?_)
      c0_hsplit_nobound
      · c0fg; exact hJsO (ent8, 1#32, ())
          ⟨he801, he8Ok, fun hd => by dsimp only at hd; exact absurd hd lrat_1ne0⟩
      have hlit := hhitOk (hhit01.resolve_left hc)
      refine wp_join_same edP (fun _ p hp => by c0fg; exact hJsO p hp) (fun JsL hJsL => ?_)
      c0_hsplit_nobound
      · c0fg; have hlc1 : lastCh8 = 1#32 := hc
        have hm4 : p1.snd.fst = 4#32 := by
          rcases hm34 with hm3 | hm4
          · have h0 := (hS3 hm3).1; rw [h0] at hlc1; exact absurd hlc1 (by decide)
          · exact hm4
        exact hJsL (1#32, 1#32, ()) ⟨Or.inr rfl, fun _ => ((hS4 hm4 hhc1) hlit).1 hlc1,
          fun hd => absurd hd (by decide)⟩
      · c0fg; have hlc0 : lastCh8 = 0#32 := hlc01.resolve_right hc
        refine hJsL (ent8, done8, ()) ⟨he801, he8Ok, fun _ => ?_⟩
        refine ⟨fun hm => by rw [hm] at hm34; rcases hm34 with h | h <;> exact absurd h (by decide),
          fun hm => by rw [hm] at hm34; rcases hm34 with h | h <;> exact absurd h (by decide),
          fun hm => ⟨(hS3 hm).2.1, (hS3 hm).2.2 hhc1 hlit⟩, fun hm => ((hS4 hm hhc1) hlit).2 hlc0⟩
  · c0fg; have hhc0 : haveChk8 = 0#32 := hhc01.resolve_right hc
    have hd81 : done8 = 1#32 := by
      refine hd801.resolve_left fun hd0 => ?_
      have h1 := hhcIff.mpr hd0; rw [hhc0] at h1; exact absurd h1 (by decide)
    exact hJsED (ent8, done8, ()) ⟨he801, he8Ok, fun hd0 => by
      dsimp only at hd0; rw [hd81] at hd0; exact absurd hd0 (by decide)⟩
private theorem wp_lrat_entails_mark {Γ : Env} {Q : Post [i64]} {X : XPost} {mSt : Mem 64}
    {wfMode : WfMode} {in0Ptr certPtr markPtr markPtrC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    {litMap : Array LitMapEntry} {lits : List (Literal Nat)}
    {markWs : List (BitVec 64)} {stamp : Nat}
    {stampBv : BitVec 64} {ph : CpcProbHdr} {ch : CpcCertHdr} {totNBv : BitVec 32}
    {Rmark Rbuf : Mem 64 → Prop}
    {Jent : Tup Cont [[i32]]} {et : Tup Val [i32, i32]} {ftidBv : Val i32}
    {kMode : Tup Cont [[i32]] → Tup Val [i32, i32, i32, i32] → Tup Val [i64] → Tup Val [i32] →
      Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hdag : RawDagFramed true in0Ptr in0 certPtr cert)
    (hcf : RawCertFramed cert)
    (hphEq : ph = probHdrAt in0) (hchEq : ch = certHdrAt cert)
    (_htotNEq : totNBv = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes)
    (hnodeBoundEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hmarkPtrEq : markPtrC = markPtr)
    (hmarkL : markWs.length = (⟨p, c⟩ : DagView).nNodes)
    (hmarkOk : MarkStampOk ⟨p, c⟩ litMap lits markWs stamp)
    (hstampBv : stampBv = BitVec.ofNat 64 stamp)
    (he0 : et.fst = 0#32) (hftLt : ftidBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hmMark : (array (t := i64) markPtr markWs ⋆ Rmark) mSt)
    (hmBufs : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) mSt)
    (hkMode : ∀ (JsEx : Tup Cont [[i32]]) (p1 : Tup Val [i32, i32, i32, i32])
        (pBase : Tup Val [i64]) (nCh : Tup Val [i32]) (nr : NodeRec),
      p1.fst = 0#32 → (⟨p, c⟩ : DagView).nodeRec? ftidBv.toNat = some nr →
      p1.snd.snd.fst = nr.a0.toBitVec → p1.snd.snd.snd.fst = nr.a1.toBitVec →
      ((p1.snd.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2 ∧ nCh.fst = 2#32) ∨
       (p1.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled ∧
          nCh.fst = nr.a1.toBitVec) ∨
       (p1.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled ∧
          nCh.fst = nr.a1.toBitVec) ∨
       (p1.snd.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2 ∧
          nCh.fst = nr.a1.toBitVec)) →
      pBase.fst = rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ ftidBv.toNat))
        in0Ptr certPtr in0 cert → (∀ newEnt : Val i32, (newEnt = 0#32 ∨ newEnt = 1#32) →
        (newEnt = 1#32 → DagFormulaEntailsClause ⟨p, c⟩ litMap lits ftidBv.toNat) →
        JsEx.fst (newEnt, ()) mSt) → wp Γ Q X (kMode JsEx p1 pBase nCh) mSt)
    (hJent : ∀ newEnt : Val i32, (newEnt = 0#32 ∨ newEnt = 1#32) →
      (newEnt = 1#32 → DagFormulaEntailsClause ⟨p, c⟩ litMap lits ftidBv.toNat) →
      Jent.fst (newEnt, ()) mSt) :
    wp Γ Q X (.group (sig := [[i32, i32, i32, i32]]) (fun _Js => Blocks.cons (fun p1 =>
      .group (sig := [[i32]]) (fun _Js => Blocks.cons (fun r =>
        .jump Jent.fst (Arg.var r.fst, ())) Blocks.nil) (fun JsExit =>
      .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (Arg.var p1.snd.fst, Arg.imm 0, ()))
        fun cM => .jnz (Arg.var cM.fst)
        (lratPoolBaseExpr in0Ptr certPtr ph ch ftidBv fun pBase =>
          .group (sig := [[i32]]) (fun _Js => Blocks.cons (fun nCh =>
            kMode JsExit p1 pBase nCh) Blocks.nil) (fun JsN =>
            .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var p1.snd.fst, Arg.imm 1, ()))
              fun c1 => .jnz (Arg.var c1.fst) (.jump JsN.fst (Arg.imm 2, ()))
              (.jump JsN.fst (Arg.var p1.snd.snd.snd.fst, ()))))
        (.jump JsExit.fst (Arg.var p1.fst, ())))) Blocks.nil) (fun JsOuter =>
      .let_ (Op.mk (.zext 32 64) (Arg.var ftidBv, ())) fun zf =>
      .let_ (Op.mk (.mul i64) (Arg.var zf.fst, Arg.imm 8, ())) fun mf =>
      .let_ (Op.mk (.add i64) (Arg.var markPtrC, Arg.var mf.fst, ())) fun af =>
      .load i64 (Arg.var af.fst) fun ldf =>
      .let_ (Op.mk (.and i64) (Arg.var ldf, Arg.imm 4294967295, ())) fun lof =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var lof.fst, Arg.var stampBv, ()))
        fun cHit => .jnz (Arg.var cHit.fst)
        (.jump JsOuter.fst (Arg.imm 1, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
        (lratNodeAddrExpr in0Ptr certPtr ph ch ftidBv fun fAddr =>
          .let_ (Op.mk (.add i64) (Arg.var fAddr.fst, Arg.imm 8, ())) fun pOp =>
          .load i32 (Arg.var pOp.fst) fun fopAr => .load i32 (Arg.var fAddr.fst) fun fa0 =>
          .let_ (Op.mk (.add i64) (Arg.var fAddr.fst, Arg.imm 4, ())) fun pA1 =>
          .load i32 (Arg.var pA1.fst) fun fa1 =>
          .group (sig := [[i32, i32]]) (fun _Js => Blocks.cons (fun rm =>
            .jump JsOuter.fst (Arg.var rm.fst, Arg.var rm.snd.fst, Arg.var fa0, Arg.var fa1, ()))
            Blocks.nil) (fun JsRM =>
            .let_ (Op.mk (.shl i32) (Arg.imm 1, Arg.imm 16, ())) fun s16 =>
            .let_ (Op.mk (.or i32) (Arg.imm 8, Arg.var s16.fst, ())) fun opNot =>
            .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var fopAr, Arg.var opNot.fst, ()))
              fun cNot => .jnz (Arg.var cNot.fst)
              (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun re =>
                .jump JsRM.fst (Arg.var re.fst, Arg.imm 0, ())) Blocks.nil) (fun JsN =>
                .let_ (Op.mk (.zext 32 64) (Arg.var fa0, ())) fun za0 =>
                .let_ (Op.mk (.mul i64) (Arg.var za0.fst, Arg.imm 8, ())) fun ma0 =>
                .let_ (Op.mk (.add i64) (Arg.var markPtrC, Arg.var ma0.fst, ())) fun aa0 =>
                .load i64 (Arg.var aa0.fst) fun lda0 =>
                .let_ (Op.mk (.lshr i64) (Arg.var lda0, Arg.imm 32, ())) fun hia0 =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                  (Arg.var hia0.fst, Arg.var stampBv, ())) fun cNeg =>
                .jnz (Arg.var cNeg.fst) (.jump JsN.fst (Arg.imm 1, ()))
                  (.jump JsN.fst (Arg.var et.fst, ()))))
              (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun md =>
                .jump JsRM.fst (Arg.var et.fst, Arg.var md.fst, ())) Blocks.nil) (fun JsM1 =>
                .let_ (Op.mk (.shl i32) (Arg.imm 2, Arg.imm 16, ())) fun s2 =>
                .let_ (Op.mk (.or i32) (Arg.imm 9, Arg.var s2.fst, ())) fun opA2 =>
                .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                  (Arg.var fopAr, Arg.var opA2.fst, ())) fun cA2 =>
                .jnz (Arg.var cA2.fst) (.jump JsM1.fst (Arg.imm 1, ()))
                  (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun md2 =>
                    .jump JsM1.fst (Arg.var md2.fst, ())) Blocks.nil) (fun JsM2 =>
                    .let_ (Op.mk (.shl i32) (Arg.imm 3, Arg.imm 16, ())) fun s3 =>
                    .let_ (Op.mk (.or i32) (Arg.imm 9, Arg.var s3.fst, ())) fun opAP =>
                    .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                      (Arg.var fopAr, Arg.var opAP.fst, ())) fun cAP =>
                    .jnz (Arg.var cAP.fst) (.jump JsM2.fst (Arg.imm 2, ()))
                      (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun md3 =>
                        .jump JsM2.fst (Arg.var md3.fst, ())) Blocks.nil) (fun JsM3 =>
                        .let_ (Op.mk (.shl i32) (Arg.imm 3, Arg.imm 16, ())) fun s3b =>
                        .let_ (Op.mk (.or i32) (Arg.imm 10, Arg.var s3b.fst, ())) fun opOP =>
                        .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                          (Arg.var fopAr, Arg.var opOP.fst, ())) fun cOP =>
                        .jnz (Arg.var cOP.fst) (.jump JsM3.fst (Arg.imm 3, ()))
                          (.group (sig := [[i32]]) (fun _Js => Blocks.cons (fun md4 =>
                            .jump JsM3.fst (Arg.var md4.fst, ())) Blocks.nil) (fun JsM4 =>
                            .let_ (Op.mk (.shl i32) (Arg.imm 2, Arg.imm 16, ())) fun s2b =>
                            .let_ (Op.mk (.or i32) (Arg.imm 10, Arg.var s2b.fst, ())) fun opO2 =>
                            .let_ (Op.mk (.cmp .eq i32 .bool (by decide))
                              (Arg.var fopAr, Arg.var opO2.fst, ())) fun cO2 =>
                            .jnz (Arg.var cO2.fst) (.jump JsM4.fst (Arg.imm 4, ()))
                              (.jump JsM4.fst (Arg.imm 0, ())))))))))))))) mSt := by
  let d : DagView := ⟨p, c⟩; have hinv := rawDagCtx_inv hctx
  have hmMark' : (array (t := i64) markPtrC markWs ⋆ Rmark) mSt := by
    rw [hmarkPtrEq]; exact hmMark
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) mSt := (by fperm hmBufs)
  subst hphEq hchEq; refine wp_join_same (fun p1 => (p1.fst = 0#32 ∨ p1.fst = 1#32) ∧
      (p1.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
      (p1.snd.fst = 0#32 ∨ p1.fst = 0#32 ∧ ∃ nr : NodeRec, d.nodeRec? ftidBv.toNat = some nr ∧
        p1.snd.snd.fst = nr.a0.toBitVec ∧ p1.snd.snd.snd.fst = nr.a1.toBitVec ∧
        ((p1.snd.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2) ∨
         (p1.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled) ∨
         (p1.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled) ∨
         (p1.snd.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2))))
    (fun _ p1 hp1 => by
      rcases hp1 with ⟨h01, hEnt, hMode⟩
      refine wp_join_same (fun r => (r.fst = 0#32 ∨ r.fst = 1#32) ∧
          (r.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat))
        (fun _ r hr => by c0fg; exact hJent r.fst hr.1 hr.2)
        (fun JsExit hJsExit => ?_)
      c0_hsplit_nobound; rotate_left; · c0fg; exact hJsExit (p1.fst, ()) ⟨h01, hEnt⟩
      rcases hMode with h0 | ⟨hp0, nr, hnr, ha0, ha1, hcases⟩
      · exact absurd h0 hc
      · refine lrat_wp_pool_base_join hctx hcf hcertFit hftLt hmCert fun pBase hBase => ?_
        refine wp_join_same (fun nCh =>
            (p1.snd.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2 ∧
              nCh.fst = 2#32) ∨
            (p1.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled ∧
              nCh.fst = nr.a1.toBitVec) ∨
            (p1.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled ∧
              nCh.fst = nr.a1.toBitVec) ∨
            (p1.snd.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2 ∧
              nCh.fst = nr.a1.toBitVec))
          (fun _ nCh hnCh => hkMode (JsExit, ()) p1 (pBase, ()) nCh nr hp0 hnr ha0 ha1 hnCh hBase
            fun newEnt hn01 hnOk => hJsExit (newEnt, ()) ⟨hn01, hnOk⟩) (fun JsN hJsN => ?_)
        c0_hsplit_nobound
        · c0fg; have hm1 : p1.snd.fst = 1#32 := hc
          rcases hcases with ⟨_, hop, har⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
          · exact hJsN (2#32, ()) (Or.inl ⟨hm1, hop, har, rfl⟩)
          · rw [hm1] at h2; exact absurd h2 (by decide)
          · rw [hm1] at h3; exact absurd h3 (by decide)
          · rw [hm1] at h4; exact absurd h4 (by decide)
        · c0fg; have hne : p1.snd.fst ≠ 1#32 := hc
          apply hJsN (p1.snd.snd.snd.fst, ()); rw [ha1]
          rcases hcases with ⟨hm1, _⟩ | h | h | h
          · exact absurd hm1 hne
          · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2, rfl⟩)))
    (fun JsOuter hJsOuter => ?_)
  c0fg; refine lrat_wp_load_array_u64 markPtrC ftidBv.toNat (by rw [hmarkL]; exact hftLt) hmMark'
    (by dsimp [Arg.val]; rw [lrat_mark_idx_mul8]) ?_
  c0_hsplit_nobound
  · c0fg; have hgd : (markWs.getD ftidBv.toNat 0#64 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp := by
      rw [lrat_getD_eq (by rw [hmarkL]; exact hftLt), ← hstampBv]; exact hc
    exact hJsOuter (1#32, 0#32, 0#32, 0#32, ()) ⟨Or.inr rfl,
      fun _ => .lit hftLt (lrat_dagLitInClause_of_posMark hmarkOk hftLt hgd), Or.inl rfl⟩
  · refine lrat_wp_node_addr_join hctx hftLt fun fAddr hfAddr => ?_
    obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hftLt) hmBufs
    let raw := rawNodeRec in0 cert ftidBv.toNat
    have hmN : (bytes fAddr raw.toBytes ⋆ Rnode) mSt := by rw [hfAddr]; exact hmNode
    c0fg; refine wp_ld_nr_opar hmN (congrArg (_ + ·) rfl) ?_
    refine wp_ld_nr_a0 hmN rfl ?_; c0fg; refine wp_ld_nr_a1 hmN (congrArg (_ + ·) rfl) ?_
    obtain ⟨nr, hnr⟩ := lrat_nodeRec?_some_of_lt hftLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx hftLt hnr; dsimp only at hnb
    have ha0Eq : raw.a0 = nr.a0.toBitVec := hnb.2.2.2.2.1
    have ha1Eq : raw.a1 = nr.a1.toBitVec := hnb.2.2.2.2.2.1
    have hopEq : (raw.op_ar &&& 65535#32) = BitVec.ofNat 32 nr.op.toNat := hnb.2.2.2.2.2.2.2.1
    have harEq : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat := hnb.2.2.2.2.2.2.2.2.1
    refine wp_join_same (fun rm => (rm.fst = 0#32 ∨ rm.fst = 1#32) ∧
        (rm.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat) ∧
        (rm.snd.fst = 0#32 ∨ rm.fst = 0#32 ∧
          ((rm.snd.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2) ∨
           (rm.snd.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled) ∨
           (rm.snd.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled) ∨
           (rm.snd.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2))))
      (fun _ rm hrm => by
        rcases hrm with ⟨h01, hEnt, hMd⟩
        c0fg; refine hJsOuter (rm.fst, rm.snd.fst, raw.a0, raw.a1, ()) ⟨h01, hEnt, ?_⟩
        rcases hMd with h0 | ⟨hr0, hc⟩; exact Or.inl h0
        exact Or.inr ⟨hr0, nr, hnr, ha0Eq, ha1Eq, hc⟩) (fun JsRM hJsRM => ?_)
    c0_hsplit_nobound
    · rcases lrat_subUnwrapNot?_of_rec hctx hftLt hc with
        ⟨nr', hnr', ha0Raw', hop', har', _, hne', ha0Tot'⟩
      have ha0Eq' : raw.a0 = nr'.a0.toBitVec := ha0Raw'
      have ha0Idx : nr'.a0.toNat < markWs.length := by rw [hmarkL]; exact ha0Tot'
      refine wp_join_same (fun re => (re.fst = 0#32 ∨ re.fst = 1#32) ∧
          (re.fst = 1#32 → DagFormulaEntailsClause d litMap lits ftidBv.toNat))
        (fun _ re hre => by
          c0fg; exact hJsRM (re.fst, 0#32, ()) ⟨hre.1, hre.2, Or.inl rfl⟩) (fun JsN hJsN => ?_)
      c0fg; refine lrat_wp_load_array_u64 markPtrC nr'.a0.toNat ha0Idx hmMark'
        (by dsimp [Arg.val]; rw [ha0Eq', lrat_mark_idx_mul8, UInt32.toNat_toBitVec]) ?_
      c0_hsplit_nobound
      rotate_left; · c0fg; exact hJsN (et.fst, ()) ⟨Or.inl he0, fun h => by simp [he0] at h⟩
      c0fg; have hgd : (markWs.getD nr'.a0.toNat 0#64 >>> 32) = BitVec.ofNat 64 stamp := by
        rw [lrat_getD_eq ha0Idx, hc, hstampBv]
      have hunw : subUnwrapNot? d ftidBv.toNat = some nr'.a0 := by
        dsimp only [d, subUnwrapNot?]; rw [hnr']; dsimp only
        rw [show (nr'.ar == .inline1 && nr'.op == NodeOp.not.toUInt16) = true by
          rw [hop', har']; decide]; rfl
      exact hJsN (1#32, ()) ⟨Or.inr rfl, fun _ =>
        .lit hftLt (lrat_dagLitInClause_of_negMark hmarkOk ha0Tot' hunw hne' hgd)⟩
    · let mdP (md : Tup Val [i32]) : Prop := md.fst = 0#32 ∨
          (md.fst = 1#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .inline2) ∨
          (md.fst = 2#32 ∧ nr.op = NodeOp.and.toUInt16 ∧ nr.ar = .pooled) ∨
          (md.fst = 3#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .pooled) ∨
          (md.fst = 4#32 ∧ nr.op = NodeOp.or.toUInt16 ∧ nr.ar = .inline2)
      refine wp_join_same mdP (fun _ md hmd => by
          c0fg; exact hJsRM (et.fst, md.fst, ())
            ⟨Or.inl he0, fun h => by simp [he0] at h, hmd.imp id (fun h => ⟨he0, h⟩)⟩)
        (fun JsM1 hJsM1 => ?_)
      c0_hsplit_nobound
      · c0fg; obtain ⟨hop, har⟩ := lrat_opAr_of_eq hopEq harEq hc .and .inline2
        exact hJsM1 (1#32, ()) (Or.inr (Or.inl ⟨rfl, hop, har⟩))
      · refine wp_join_same mdP (fun _ md hmd => by c0fg; exact hJsM1 md hmd)
          (fun JsM2 hJsM2 => ?_)
        c0_hsplit_nobound
        · c0fg; obtain ⟨hop, har⟩ := lrat_opAr_of_eq hopEq harEq hc .and .pooled
          exact hJsM2 (2#32, ()) (Or.inr (Or.inr (Or.inl ⟨rfl, hop, har⟩)))
        · refine wp_join_same mdP (fun _ md hmd => by c0fg; exact hJsM2 md hmd)
            (fun JsM3 hJsM3 => ?_)
          c0_hsplit_nobound
          · c0fg; obtain ⟨hop, har⟩ := lrat_opAr_of_eq hopEq harEq hc .or .pooled
            exact hJsM3 (3#32, ()) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hop, har⟩))))
          · refine wp_join_same mdP (fun _ md hmd => by c0fg; exact hJsM3 md hmd)
              (fun JsM4 hJsM4 => ?_)
            c0_hsplit_nobound; rotate_left; · c0fg; exact hJsM4 (0#32, ()) (Or.inl rfl)
            c0fg; obtain ⟨hop, har⟩ := lrat_opAr_of_eq hopEq harEq hc .or .inline2
            exact hJsM4 (4#32, ()) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hop, har⟩))))
private theorem lrat_sub_arg_bounds_hc {a0 a1 a2 a3 a4 a5 auxB : UInt32}
    (h1 : ¬(0x04000000#64 : BitVec 64).toNat < a1.toNat % 2 ^ 64)
    (h2 : ¬auxB.toNat % 2 ^ 64 < a0.toNat % 2 ^ 64)
    (h3 : ¬(2 ^ 64 - a0.toNat % 2 ^ 64 + auxB.toNat) % 2 ^ 64 <
      (BitVec.setWidth 64 a1.toBitVec <<< (3 : Nat)).toNat)
    (h4 : ¬auxB.toNat % 2 ^ 64 < a2.toNat % 2 ^ 64)
    (h5 : ¬(2 ^ 64 - a2.toNat % 2 ^ 64 + auxB.toNat) % 2 ^ 64 < a3.toNat % 2 ^ 64)
    (h6 : ¬auxB.toNat % 2 ^ 64 < a4.toNat % 2 ^ 64)
    (h7 : ¬(2 ^ 64 - a4.toNat % 2 ^ 64 + auxB.toNat) % 2 ^ 64 < a5.toNat % 2 ^ 64) :
    a1.toNat ≤ 0x04000000 ∧ a0.toNat ≤ auxB.toNat ∧ 8 * a1.toNat ≤ auxB.toNat - a0.toNat ∧
    a2.toNat ≤ auxB.toNat ∧ a3.toNat ≤ auxB.toNat - a2.toNat ∧
    a4.toNat ≤ auxB.toNat ∧ a5.toNat ≤ auxB.toNat - a4.toNat := by
  have m32 : ∀ u : UInt32, u.toNat % 2 ^ 64 = u.toNat := fun u =>
    Nat.mod_eq_of_lt (Nat.lt_trans u.toNat_lt (by decide))
  rw [m32, show (0x04000000#64 : BitVec 64).toNat = 0x04000000 from rfl] at h1
  rw [m32, m32] at h2 h4 h6; rw [m32, m32] at h5 h7
  rw [m32, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv32_setWidth64_toNat] at h3
  have ha1 : a1.toNat ≤ 0x04000000 := Nat.le_of_not_lt h1
  have ha0 : a0.toNat ≤ auxB.toNat := Nat.le_of_not_lt h2
  have ha2 : a2.toNat ≤ auxB.toNat := Nat.le_of_not_lt h4
  have ha4 : a4.toNat ≤ auxB.toNat := Nat.le_of_not_lt h6
  have hm64 : auxB.toNat < 2 ^ 64 := Nat.lt_trans auxB.toNat_lt (by decide)
  refine ⟨ha1, ha0, ?_, ha2, ?_, ha4, ?_⟩
  · have hsh : a1.toNat * 8 % 2 ^ 64 = 8 * a1.toNat := by
      rw [Nat.mul_comm, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 ha1) (by decide))]
    rw [lrat_sub_mod64 ha0 hm64] at h3; change ¬auxB.toNat - a0.toNat < a1.toNat * 8 % 2 ^ 64 at h3
    rw [hsh] at h3; exact Nat.le_of_not_lt h3
  · rw [lrat_sub_mod64 ha2 hm64] at h5; exact Nat.le_of_not_lt h5
  · rw [lrat_sub_mod64 ha4 hm64] at h7; exact Nat.le_of_not_lt h7
private theorem lrat_u32_add_le_hc {x y z : UInt32}
    (h : (x.toNat + y.toNat) % 2 ^ 64 ≤ z.toNat % 2 ^ 64) : x.toNat + y.toNat ≤ z.toNat := by
  rwa [Nat.mod_eq_of_lt (lrat_u32_add_lt64 x.toNat_lt y.toNat_lt),
    Nat.mod_eq_of_lt (Nat.lt_trans z.toNat_lt (by decide))] at h
private theorem lrat_mark_lt_hc {swBv : BitVec 64} {mv totN : Nat}
    (hswGe : 256 ≤ swBv.toNat) (hv2tLe : 8 * ((mv + 2) / 2) ≤ swBv.toNat - 128)
    (hv2tNat : ((BitVec.ofNat 64 mv + 2#64) >>> (1 : Nat) <<< (3 : Nat)).toNat =
      8 * ((mv + 2) / 2))
    (hmarkNat : (BitVec.setWidth 64 (BitVec.ofNat 32 totN) <<< (3 : Nat)).toNat = 8 * totN)
    (h : ¬(2 ^ 64 - ((BitVec.ofNat 64 mv + 2#64) >>> (1 : Nat) <<< (3 : Nat)).toNat +
      (2 ^ 64 - (128#64 : BitVec 64).toNat + swBv.toNat)) % 2 ^ 64 ≤
      (BitVec.setWidth 64 (BitVec.ofNat 32 totN) <<< (3 : Nat)).toNat) :
    8 * totN < (swBv.toNat - 128) - 8 * ((mv + 2) / 2) := by
  rw [hv2tNat, hmarkNat, show (128#64 : BitVec 64).toNat = 128 from rfl] at h
  have h128 : 128 ≤ swBv.toNat := Nat.le_trans (by decide) hswGe
  have hsl : swBv.toNat < 2 ^ 64 := swBv.isLt
  have hsub : (2 ^ 64 - 8 * ((mv + 2) / 2) + (2 ^ 64 - 128 + swBv.toNat)) % 2 ^ 64 =
      (swBv.toNat - 128) - 8 * ((mv + 2) / 2) := by
    rw [Nat.add_mod, lrat_sub_mod64 h128 hsl, Nat.mod_add_mod]
    exact lrat_sub_mod64 hv2tLe (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsl)
  rw [hsub] at h; exact Nat.lt_of_not_ge h
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private c0_subexpr_slice! lratPrologueSlice from cpc_check_sub_lrat_body at []
  cut [kClauseLoop at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
    to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_group, body 0,
    to_jnz, jnzF, after_call "lb_parse_dimacs_header", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
    to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
    to_group]]
public theorem cpc_check_sub_lrat_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hHdr : Γ.Has "lb_parse_dimacs_header"
    lbParseDimacsHeaderSpec) (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec) (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hParseCl : Γ.Has
    "cpc_lrat_parse_clause" cpcLratParseClauseSpec) (_hEntails : Γ.Has "cpc_lrat_formula_entails_cl"
    cpcLratFormulaEntailsClSpec) : ∀ xs m Q X, cpcCheckSubLratSpec xs m Q X → Func.wp Γ
    cpc_check_sub_lrat_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0,
    cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact,
    hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; have hwlLt64 : workLen.toNat < 2 ^ 64 := workLen.isLt
  have hret0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)
      m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M : Q (0#64, ()) m := hret0 m hm
  rcases lrat_sub_step_props hact with ⟨hctx, hdag, hcf, hcHdr, hcertFit, hworkFit, hstEq,
    htotND32, haNodesSz, hnodePack, hscrLeWl, hnStepsLeFact, hauxLen, hauxEndBnd, hauxEq,
    hpremSz, hargSz, hstep4, hstepBnd, hnextLe, hpremsAt, hargsAt, hflZeroIff, hnpEq, hnaEq,
    hnodeBoundEq, hstIn0, hstCert, hstWorkLen, hstFactOff, hstScrOff, hstTotN, hchAuxB, hresPrems⟩
  change wl.scratchOff ≤ workLen.toNat at hscrLeWl
  let auxOff := c.header.layout.auxOff; let stepOff := c.header.layout.stepOff
  let ch := certHdrAt cert; let sh := stepHdrAt cert (stepOff + 4 * pos)
  have hmUnp : (bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.factOff) ws.fact ⋆ region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆ array (t :=
      i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.markOff) ws.mark ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F) m := by
    have h1 := hm; dsimp only [wl, remScr] at h1 ⊢; rw [cpcWork_at_eq] at h1; fperm h1
  have hmSt : (bytes workPtr ws.state.toBytes ⋆ (array (t := i32) (workPtr + BitVec.ofNat 64
      wl.factOff) ws.fact ⋆ region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆ array (t :=
      i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.markOff) ws.mark ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m :=
    (by fperm hmUnp)
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆
      CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hcertLe64 : cert.length ≤ 2 ^ 64 := lrat_len_le64 hcertFit
  rcases lrat_step_bnds hstep4 hstepBnd hnextLe c.header.stepWords.toNat_lt with
    ⟨hsh16, hstepMul, hstepFullBnd, hpremBnd', hnPrem32⟩
  have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 hmCert
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hsh16 hcertLe64 hmCert
  fsplit_wp lratPrologueSlice_eq
  refine wp_let_tail fun kClauseLoop hkClauseLoop => ?_
  unfold lratPrologueSlice
  refine wp_ld_st0_eq hmSt rfl hstIn0 ?_; c0fg
  refine wp_ld_st64_eq 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr hstCert ?_
  c0fg; c0_hcall hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; dsimp only; rw [← hcHdr]; c0fg
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl)
    (CpcCertHdr.toBytes_length ch) (by decide) (CpcCertHdr.slice_aux_bytes ch) ?_; rw [hchAuxB]
  c0fg; refine wp_ld_sh_off 8 hmSh (by rw [hstepPtr]; rfl) (by decide) sh.slice_n_prem ?_
  refine wp_ld_sh0 hmSh hstepPtr ?_
  frecipe lrat_ret0 hret0M hopcFl
  have hsFlags0 : s.header.flags = stepFlagNone := hflZeroIff.mp (by rw [hopcFl]; rfl)
  c0fg; refine wp_ld_sh_off 12 hmSh (by rw [hstepPtr]; rfl) (by decide) sh.slice_n_arg ?_
  frecipe lrat_ret0 hret0M hna6
  have hsNa6 : s.args.size = 6 := (by rw [hargSz, hnaEq, hna6]; rfl)
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, hstepMul]
  have haidxVal : ∀ k < 6, ((4#64 + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat = 4 +
      s.header.nPrem.toNat + k := fun k hk => lrat_aidx_val hnpEq hk
  have readArg : ∀ k (hk : k < 6) {aIdx : Arg Val i64}
      {cont : Tup Val [i32] → Expr Val Cont [i64]},
      aIdx.val.toNat = 4 + s.header.nPrem.toNat + k →
      wp Γ Q X (cont ((s.args[k]'(hsNa6.symm ▸ hk)).toBitVec, ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := fun k hk _ _ ha hc =>
    lrat_wp_read_step_arg hRd32 (stepOff := stepOff) k hk (by rw [hnaEq, hna6]; rfl) hargSz
      hcertFit hstepPtrW hstepFullBnd hargsAt hmCert ha hc
  c0fg; refine readArg 0 (by decide) (by simpa using haidxVal 0 (by decide)) ?_
  c0fg; refine readArg 1 (by decide) (haidxVal 1 (by decide)) ?_
  c0fg; refine readArg 2 (by decide) (haidxVal 2 (by decide)) ?_
  c0fg; refine readArg 3 (by decide) (haidxVal 3 (by decide)) ?_
  c0fg; refine readArg 4 (by decide) (haidxVal 4 (by decide)) ?_
  c0fg; refine readArg 5 (by decide) (haidxVal 5 (by decide)) ?_
  let a0 := s.args[0]'(hsNa6.symm ▸ by decide); let a1 := s.args[1]'(hsNa6.symm ▸ by decide)
  let a2 := s.args[2]'(hsNa6.symm ▸ by decide); let a3 := s.args[3]'(hsNa6.symm ▸ by decide)
  let a4 := s.args[4]'(hsNa6.symm ▸ by decide); let a5 := s.args[5]'(hsNa6.symm ▸ by decide)
  let args : SubLratArgs := ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩
  have hsubArgs : s.subLratArgs? = some args := by
    unfold StepRec.subLratArgs?; simp [hsNa6, hsFlags0, stepFlagNone, args, a0, a1, a2, a3, a4, a5]
  frecipe lrat_ret0 hret0M hnlMaxB; frecipe lrat_ret0 hret0M hlmOffB
  frecipe lrat_ret0 hret0M hlmLenB; frecipe lrat_ret0 hret0M hdimOffB
  frecipe lrat_ret0 hret0M hdimLenB; frecipe lrat_ret0 hret0M hlratOffB
  frecipe lrat_ret0 hret0M hlratLenB
  obtain ⟨hnlMax, hlmOffLe, hlmLenLe, hdimOffLe, hdimLenLe, hlratOffLe, hlratLenLe⟩ :=
    lrat_sub_arg_bounds_hc (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5)
      hnlMaxB hlmOffB hlmLenB hdimOffB hdimLenB hlratOffB hlratLenB
  c0fg; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ (a2.toNat +
      a3.toNat ≤ a4.toNat ∨ a4.toNat + a5.toNat ≤ a2.toNat)) (fun _ _ m' hD => ?_)
    (fun Jdisj hJdisj => by
      c0_hsplit_nobound
      · c0fg; exact hJdisj () m ⟨rfl, Or.inl (lrat_u32_add_le_hc hc)⟩
      · c0_hsplit_nobound
        · c0fg; exact hJdisj () m ⟨rfl, Or.inr (lrat_u32_add_le_hc hc)⟩
        · c0fg; exact hret0M)
  rcases hD with ⟨hm', hdisjDL⟩; subst m'; try dsimp only [Blocks.get]; c0fg
  refine wp_ld_st64_eq 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len
    hstWorkLen ?_; c0fg
  refine wp_ld_st64_eq 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off
    hstScrOff ?_; c0fg
  rcases lrat_clamp_sw_props rfl hscrLeWl hwlLt64 with ⟨hrawSw, hswT, hswF⟩
  refine wp_join_state (fun sw : BitVec 64 => (sw, ())) (fun sw m' => m' = m ∧ sw.toNat ≤ remScr ∧
      sw.toNat ≤ 0x40000000 ∧ sw.toNat % 8 = 0) (fun _ swBv m' hSw => ?_)
    (fun Jsw hJsw => by
      c0_hsplit_nobound
      · c0fg
        exact hJsw 0x40000000#64 m ⟨rfl, hswT (by rw [BitVec.ult, decide_eq_true_eq]; exact hc)⟩
      · c0fg; exact hJsw _ m ⟨rfl, hswF (by rw [BitVec.ult, decide_eq_false_iff_not]; exact hc)⟩)
  rcases hSw with ⟨hm', hswLeRem, _, hswMod8⟩; subst m'; (try dsimp only [Blocks.get])
  frecipe lrat_ret0 hret0M hswGeB
  have hswGe256 : 256 ≤ swBv.toNat := Nat.le_of_not_lt hswGeB
  have hsw32Eq : ∀ u : UInt32, BitVec.setWidth 64 u.toBitVec = BitVec.ofNat 64 u.toNat := fun u =>
    by apply BitVec.eq_of_toNat_eq; rw [bv32_setWidth64_toNat,
        bv64_ofNat_toNat_of_lt (Nat.lt_trans u.toNat_lt (by decide))]; rfl
  let dimPtr := (certPtr + BitVec.ofNat 64 auxOff) + BitVec.setWidth 64 a2.toBitVec
  let dimEnd := dimPtr + BitVec.setWidth 64 a3.toBitVec
  let lratPtr := (certPtr + BitVec.ofNat 64 auxOff) + BitVec.setWidth 64 a4.toBitVec
  let scr := workPtr + BitVec.ofNat 64 wl.scratchOff
  let dimBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
  let lratBytes := sliceBytes cert (auxOff + a4.toNat) a5.toNat
  rcases lrat_carve_dims (dimPtr := dimPtr) (dimEnd := dimEnd) (lratPtr := lratPtr) (scr := scr)
    rfl rfl rfl rfl hsw32Eq hcertFit hauxEq hauxEndBnd hdimOffLe hdimLenLe hlratOffLe hlratLenLe
    hworkFit hscrLeWl rfl with ⟨hdimBLen, hlratBLen, hdimAuxEq, hdimPtrEq, hlratPtrEq, hdimEndEq,
      hdimFit, hlratFit, hscrFit⟩
  c0fg; refine wp_ld_st64_eq 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off
    hstScrOff ?_; c0fg
  let Rfix : Mem 64 → Prop := bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      bytes in0Ptr in0 ⋆ F
  have h80LeRem : 80 ≤ remScr :=
    Nat.le_trans (by decide : 80 ≤ 256) (Nat.le_trans hswGe256 hswLeRem)
  have hscrSplit := region_split_eq (a := scr) (n1 := 80) (n2 := remScr - 80) (n := remScr)
    (Nat.add_sub_of_le h80LeRem) (lrat_len_le64 hscrFit)
  have hmScr0 : (region scr 80 ⋆ region (scr + 80#64) (remScr - 80) ⋆ bytes certPtr cert ⋆
      Rfix) m := by
    have h1 : (region scr remScr ⋆ bytes certPtr cert ⋆ Rfix) m := by fperm hmUnp
    rw [hscrSplit] at h1; fperm h1
  have hdimAux : c.header.layout.auxOff + a2.toNat + a3.toNat ≤ cert.length :=
    Nat.add_assoc .. ▸ Nat.le_trans
      (Nat.add_le_add_left (Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hdimOffLe hdimLenLe) _)
      hauxEndBnd
  have hdimSlice := bytes_slice certPtr cert (auxOff + a2.toNat) a3.toNat hdimAux hcertLe64
  let RdimRest : Mem 64 → Prop := bytes certPtr (cert.take (auxOff + a2.toNat)) ⋆ bytes (certPtr +
      BitVec.ofNat 64 (auxOff + a2.toNat + a3.toNat)) (cert.drop (auxOff + a2.toNat + a3.toNat))
  have hcertDimEq : bytes certPtr cert = (bytes dimPtr dimBytes ⋆ RdimRest) := by
    rw [hdimSlice, ← hdimPtrEq]; rfl
  have hmHdrCall : (Eq (dimBytes.At dimPtr) ⋆ region scr 80 ⋆ (RdimRest ⋆
      region (scr + 80#64) (remScr - 80) ⋆ Rfix)) m := by
    rw [hcertDimEq] at hmScr0; fperm [bytes] hmScr0
  have uncarve80 : ∀ m', (region scr 80 ⋆ region (scr + 80#64) (remScr - 80) ⋆ bytes certPtr cert ⋆
      Rfix) m' → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m' :=
    fun m' hm' => by
      have h1 : ((region scr 80 ⋆ region (scr + 80#64) (remScr - 80)) ⋆ bytes certPtr cert ⋆
          Rfix) m' := by fperm hm'
      rw [← hscrSplit] at h1; dsimp only [wl, remScr]; rw [cpcWork_at_eq]; fperm h1
  c0_hcall hHdr
  refine ⟨dimPtr, scr, dimBytes, _, by dsimp only [dimPtr, dimEnd] at hdimEndEq; rw [← hdimEndEq],
    hdimFit, Nat.lt_of_le_of_lt (Nat.add_le_add_left h80LeRem _) hscrFit, hmHdrCall,
    fun rH mH hHdrRes => ?_⟩
  dsimp only; cases hphDim : parseHeader dimBytes with
  | none =>
    rw [hphDim] at hHdrRes; rcases hHdrRes with ⟨rfl, hmH0⟩
    have hmH0' := uncarve80 mH (by rw [hcertDimEq]; fperm [bytes] hmH0); c0_hsplit_nobound
    · c0fg; exact hret0 mH hmH0'
    · exact absurd trivial hc
  | some hdrT =>
    rcases hdrT with ⟨mv, nc, rest0⟩; rw [hphDim] at hHdrRes
    rcases hHdrRes with ⟨rfl, hmvB, hncB, hrest0Eq, hrest0Le, w2, w3, w4, w5, w6, w7, w8, hmH1⟩
    rw [word8Array_eq_array64_loc] at hmH1
    let hdrWs : List (BitVec 64) := [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6,
        w7, w8, dimPtr + BitVec.ofNat 64 (dimBytes.length - rest0.length)]
    have hmH1Full : (array (t := i64) scr hdrWs ⋆ (bytes certPtr cert ⋆
        region (scr + 80#64) (remScr - 80) ⋆ Rfix)) mH := by
      rw [hcertDimEq]; fperm [bytes] hmH1
    c0_hsplit_nobound
    · exact absurd hc (by decide)
    c0fg; refine lrat_wp_load_array_u64 scr 0 (by simp [hdrWs]) hmH1Full
      (by dsimp [Arg.val, scr, wl]) ?_; c0fg
    refine lrat_wp_load_array_u64 scr 1 (by simp [hdrWs]) hmH1Full (by dsimp [Arg.val]) ?_; c0fg
    refine lrat_wp_load_array_u64 scr 9 (by simp [hdrWs]) hmH1Full (by dsimp [Arg.val]) ?_
    dsimp only [hdrWs, List.getElem_cons_zero, List.getElem_cons_succ]
    have hmReg80 : (region scr 80 ⋆ region (scr + 80#64) (remScr - 80) ⋆ bytes certPtr cert ⋆
        Rfix) mH := (lrat_hdr_carve_mem (by simp [hdrWs]) hmH1Full).1
    have hmStH : (bytes workPtr ws.state.toBytes ⋆ (array (t := i64) scr hdrWs ⋆ bytes certPtr
        cert ⋆ region (scr + 80#64) (remScr - 80) ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
        wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ bytes in0Ptr in0 ⋆ F))
        mH := (lrat_hdr_carve_mem (by simp [hdrWs]) hmH1Full).2.1
    have hmScr80 : (region (scr + 80#64) (remScr - 80) ⋆ (array (t := i64) scr hdrWs ⋆
        bytes certPtr cert ⋆ Rfix)) mH := (lrat_hdr_carve_mem (by simp [hdrWs]) hmH1Full).2.2
    have hret0H : Q (0#64, ()) mH := hret0 mH (uncarve80 mH hmReg80); c0fg
    refine wp_ld_st32_eq 108 hmStH (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_total_nodes hstTotN ?_
    rcases lrat_mark_carve_arith hswGe256 hswLeRem hscrFit hmvB htotND32 with
      ⟨hv2tNat, hmarkNat, hsw128Nat, hsubNat, hmvNat, hscr128Fit⟩
    frecipe lrat_ret0 hret0H hv2tLeB
    have hv2tLe : 8 * ((mv + 2) / 2) ≤ swBv.toNat - 128 := by
      rw [← hsw128Nat, ← hv2tNat]; exact Nat.le_of_not_lt hv2tLeB
    frecipe lrat_ret0 hret0H hmLtB
    have hmLt : 8 * d.nNodes < (swBv.toNat - 128) - 8 * ((mv + 2) / 2) :=
      lrat_mark_lt_hc hswGe256 hv2tLe hv2tNat hmarkNat hmLtB
    obtain ⟨outWs0, v2tWs0, markWs0, clWs0, hout0L, hv2t0L, hmark0L, hcl0L, hcap1, hdiv8,
      hmCarv0⟩ := lrat_carve_mark_scratch hswLeRem hswGe256 hswMod8 hscrFit hv2tLe hmLt hmScr80
    have hmInit0 : (array (t := i32) (scr + 128#64) v2tWs0 ⋆ (array (t := i64) (scr + 80#64)
        outWs0 ⋆ region (scr + 96#64) 32 ⋆ array (t := i64) (scr + 128#64 + BitVec.ofNat 64
          (8 * ((mv + 2) / 2))) markWs0 ⋆ array (t := i64) (scr + 128#64 + BitVec.ofNat 64
          (8 * ((mv + 2) / 2)) + BitVec.ofNat 64 (8 * d.nNodes)) clWs0 ⋆ region (scr +
          BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆ array (t := i64) scr hdrWs ⋆
        bytes certPtr cert ⋆ Rfix)) mH := by fperm hmCarv0
    c0fg; have hmvV2t : mv + 1 ≤ v2tWs0.length := hv2t0L.symm ▸ lrat_mv_le_2div2 mv
    refine wp_lrat_init_v2t_loop hmvB hmvV2t hmInit0
      fun v2tWs1 m1 hv2t1L hv2tZero hm1 => ?_
    let markPtr := scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2))
    let clBuf := markPtr + BitVec.ofNat 64 (8 * d.nNodes)
    have hv2tMkLe : 8 * ((mv + 2) / 2) + 8 * d.nNodes ≤ swBv.toNat - 128 :=
      Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hv2tLe (Nat.le_of_lt hmLt)
    have hret0Carv : ∀ (v2tWs' : List (BitVec 32)) (markWs' outWs' clWs' : List (BitVec 64))
        (m' : Mem 64), v2tWs'.length = v2tWs0.length → markWs'.length = markWs0.length →
        outWs'.length = outWs0.length → clWs'.length = clWs0.length →
        (array (t := i32) (scr + 128#64) v2tWs' ⋆ array (t := i64) markPtr markWs' ⋆
          array (t := i64) (scr + 80#64) outWs' ⋆ region (scr + 96#64) 32 ⋆ array (t := i64)
          clBuf clWs' ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
          array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix) m' → Q (0#64, ()) m' :=
      fun v2tWs' markWs' outWs' clWs' m' hvL hmL hoL hcL hm' => by
        have hmRe := lrat_uncarve_mark_scratch (Rfix := Rfix) hm' hswLeRem hswGe256 hscrFit
          rfl (hoL.trans hout0L) (hvL.trans hv2t0L) (hmL.trans hmark0L) (hcL.trans hcl0L)
          hv2tMkLe hdiv8 rfl rfl
        rw [hscrSplit] at hmRe; exact hret0 m' (uncarve80 m' (by fperm hmRe))
    have hlmAuxB : a0.toNat + 8 * a1.toNat ≤ c.header.auxBytes.toNat :=
      Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hlmOffLe hlmLenLe
    obtain ⟨litMap, hdecLm, hlmSz, hlmGet⟩ := lrat_decodeLitMap?_of_bound (aux := c.aux)
      (off := a0.toNat) (n := a1.toNat) (hauxLen ▸ hlmAuxB)
    let lmPtr := certPtr + BitVec.ofNat 64 c.header.layout.auxOff + BitVec.setWidth 64 a0.toBitVec
    have hlmPtrEq : lmPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + a0.toNat) := by
      dsimp only [lmPtr]; rw [hsw32Eq a0, BitVec.add_assoc, ← BitVec.ofNat_add]
    change (array (t := i32) (scr + 128#64) _ ⋆ _) m1 at hm1
    have hm1Lm := lrat_init_v2t_to_lm_mem (hm1 := hm1); c0fg
    have ha1_64 : (BitVec.setWidth 64 a1.toBitVec).toNat = a1.toNat := by
      rw [bv32_setWidth64_toNat]; rfl
    have htotN64 : (BitVec.setWidth 64 (BitVec.ofNat 32 d.nNodes)).toNat = d.nNodes := by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotND32]
    refine wp_lrat_litmap_v2t_loop hSpack hAux32 hdag hcertFit hauxEq hnodeBoundEq haNodesSz
      hnodePack htotND32 hmvB ha1_64 hnlMax hmvNat htotN64 hlmPtrEq hlmAuxB hauxEndBnd
      (hv2t1L.symm ▸ hmvV2t) hv2tZero hlmSz
      hlmGet hm1Lm (fun v2tWs' m' hvL hm' => by
        change (array (t := i32) (scr + 128#64) _ ⋆ _) m' at hm'
        exact hret0Carv v2tWs' markWs0 outWs0 clWs0 m' (hvL.trans hv2t1L) rfl rfl rfl
          (by fperm hm'))
      fun v2tWs2 m2 hv2t2L hv2tOk hm2 => ?_
    change (array (t := i32) (scr + 128#64) _ ⋆ _) m2 at hm2
    have hmarkPtrEq : scr + 128#64 + ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
        (OfNat.ofNat 3 : Nat)) = markPtr := by
      dsimp only [markPtr]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [hv2tNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt hv2tLe (Nat.lt_of_le_of_lt (Nat.sub_le _ _) swBv.isLt))]
    let markPtrC := scr + 128#64 + ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat))
    have hm2Mk : (array (t := i64) markPtrC markWs0 ⋆ (array (t := i32) (scr + 128#64) v2tWs2 ⋆
        array (t := i64) (scr + 80#64) outWs0 ⋆ region (scr + 96#64) 32 ⋆ array (t := i64)
        clBuf clWs0 ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
        array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix)) m2 := by
      dsimp only [markPtrC]; rw [hmarkPtrEq]; fperm hm2
    refine wp_lrat_zero_mark_loop htotND32 (by rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htotND32]) hmark0L hm2Mk fun markWs1 m3 hmark1L hmarkBnd0 hm3 => ?_
    have hm3' : (array (t := i64) markPtr markWs1 ⋆ (array (t := i32) (scr + 128#64) v2tWs2 ⋆
        array (t := i64) (scr + 80#64) outWs0 ⋆ region (scr + 96#64) 32 ⋆ array (t := i64)
        clBuf clWs0 ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
        array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix)) m3 := by
      rw [← hmarkPtrEq]; exact hm3
    let ph := probHdrAt in0; have hinv := rawDagCtx_inv hctx
    obtain ⟨hmPh3, hmCh3, hmSt3⟩ := lrat_focus_hdrs_after_zero hdag.1.1
      (lrat_len_le64 hdag.2.1) hcf.1 hcertLe64 hm3'
    c0fg; refine wp_load_hdr64_u32 16 hmPh3 (congrArg (_ + ·) rfl)
      (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_nodes ph) ?_
    c0fg; refine wp_load_hdr64_u32 8 hmPh3 (congrArg (_ + ·) rfl)
      (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    c0fg; refine wp_load_hdr64_u32 12 hmPh3 (congrArg (_ + ·) rfl)
      (CpcProbHdr.toBytes_length ph) (by decide) (CpcProbHdr.slice_n_syms ph) ?_
    c0fg; refine wp_load_hdr64_u32 8 hmCh3 (congrArg (_ + ·) rfl)
      (CpcCertHdr.toBytes_length ch) (by decide) (CpcCertHdr.slice_n_sorts_x ch) ?_
    c0fg; refine wp_load_hdr64_u32 12 hmCh3 (congrArg (_ + ·) rfl)
      (CpcCertHdr.toBytes_length ch) (by decide) (CpcCertHdr.slice_n_syms_x ch) ?_
    c0fg; refine wp_ld_st64_eq 48 hmSt3 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_fact_off hstFactOff ?_; c0fg
    rcases lrat_clbuf_arith_bounds rfl rfl hmvB htotND32 hscrFit hswLeRem hv2tNat hmarkNat hsubNat
        hv2tLe hmLt hcl0L hdiv8 with ⟨hclBufEq, hclCapEq, hclBufFit, houtPtrFit⟩
    dsimp only [scr, wl, d] at hclBufEq hclCapEq hclBufFit houtPtrFit
    rw [show (2 : BitVec 64) = 2#64 from rfl] at hclBufEq hclCapEq
    rw [show (128 : BitVec 64) = 128#64 from rfl] at hclCapEq
    have hdimEndEq2 : certPtr + BitVec.ofNat 64 c.header.layout.auxOff +
        BitVec.setWidth 64 a2.toBitVec + BitVec.setWidth 64 a3.toBitVec =
        dimPtr + BitVec.ofNat 64 dimBytes.length := hdimEndEq
    have hncMod64 : nc % 2 ^ 64 = nc := Nat.mod_eq_of_lt (lrat_dim_lt64 hncB)
    rw [← hkClauseLoop]
    refine wp_loop_inv (ts := [i64, i64]) (fun q mL => q.2.1.toNat ≤ nc ∧
        ∃ curIdx, ∃ cnfAcc : CNF Nat, ∃ outWs markWs clWs : List (BitVec 64),
          curIdx ≤ dimBytes.length ∧ q.1 = dimPtr + BitVec.ofNat 64 curIdx ∧
          outWs.length = 2 ∧ markWs.length = d.nNodes ∧ clWs.length = clWs0.length ∧
          MarkStampBounded markWs d.nNodes q.2.1.toNat ∧ parseClauses mv nc CNF.empty rest0 =
            parseClauses mv (nc - q.2.1.toNat) cnfAcc (dimBytes.drop curIdx) ∧
          (∀ cl ∈ cnfAcc.clauses.toList,
            ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat) ∧
          (array (t := i64) markPtr markWs ⋆ (array (t := i32) (scr + 128#64) v2tWs2 ⋆
            array (t := i64) (scr + 80#64) outWs ⋆ region (scr + 96#64) 32 ⋆ array (t := i64)
            clBuf clWs ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
            array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix)) mL)
      (fun q _ => nc - q.2.1.toNat) (fun Jci hJci => by
        c0fg; exact hJci (dimPtr + BitVec.ofNat 64 (dimBytes.length - rest0.length), 0#64, ()) m3
          ⟨Nat.zero_le _, dimBytes.length - rest0.length, CNF.empty, outWs0, markWs1, clWs0,
            Nat.sub_le _ _, rfl, hout0L, hmark1L, rfl, hmarkBnd0, by simp [← hrest0Eq],
            fun _ hmem => by simp [CNF.empty] at hmem, hm3'⟩)
      (fun Jci q mL hInvCi ihCi => ?_)
    rcases q with ⟨curBv, ciBv, ⟨⟩⟩
    rcases hInvCi with ⟨hciLe, curIdx, cnfAcc, outWs, markWs, clWs, hcurLe, hcurEq,
      houtL, hmarkL, hclL, hmarkBnd, hpcInv, hcnfEnt, hmL⟩
    subst hcurEq; c0_hsplit_nobound
    · have hciLt : ciBv.toNat < nc := hncMod64 ▸ hc
      rcases outWs with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;> simp at houtL
      have hmParseCl : (bytes dimPtr dimBytes ⋆ array (t := i64) clBuf clWs ⋆ array (t := i64)
          (scr + 80#64) [o0, o1] ⋆ (RdimRest ⋆ array (t := i64) markPtr markWs ⋆ array (t := i32)
          (scr + 128#64) v2tWs2 ⋆ region (scr + 96#64) 32 ⋆ region (scr +
          BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆ array (t := i64) scr hdrWs ⋆ Rfix))
          mL := by have h1 := hmL; rw [hcertDimEq] at h1; fperm h1
      c0fg; c0_hcall hParseCl
      refine ⟨dimPtr, dimBytes, curIdx, clWs, o0, o1, _, hdimFit, hcurLe, rfl, hdimEndEq2,
        by exact hclCapEq.trans hclL.symm,
        by erw [hclBufEq]; rw [hclL]; exact hclBufFit, houtPtrFit,
        by rw [hmvNat]; exact hmvB, by erw [hclBufEq]; exact hmParseCl,
        fun rcP o0p o1p clWsP mP h01P hclPL hmP hparseOk => ?_⟩
      erw [hclBufEq] at hmP
      change (bytes dimPtr dimBytes ⋆ array (t := i64) clBuf clWsP ⋆
        array (t := i64) (scr + 80#64) [o0p, o1p] ⋆ _) mP at hmP
      have hmPFull : (array (t := i32) (scr + 128#64) v2tWs2 ⋆ array (t := i64) markPtr markWs ⋆
          array (t := i64) (scr + 80#64) [o0p, o1p] ⋆ region (scr + 96#64) 32 ⋆ array (t := i64)
          clBuf clWsP ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
          array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix) mP := by
        rw [hcertDimEq]; fperm hmP
      c0_hsplit_nobound
      · c0fg; exact hret0Carv v2tWs2 markWs [o0p, o1p] clWsP mP (hv2t2L.trans hv2t1L)
          (hmarkL.trans hmark0L.symm) hout0L.symm (hclPL.trans hclL) hmPFull
      obtain ⟨nClNat, nxtIdx, cl, hcurNxt, hnxtLe, hnClLeP, ho0p, ho1p, hparseCl, hclLits⟩ :=
        hparseOk (h01P.resolve_left hc)
      rw [hmvNat] at hparseCl
      have hmOutP : (array (t := i64) (scr + 80#64) [o0p, o1p] ⋆ (array (t := i32) (scr + 128#64)
          v2tWs2 ⋆ array (t := i64) markPtr markWs ⋆ region (scr + 96#64) 32 ⋆ array (t := i64)
          clBuf clWsP ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆
          array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix)) mP :=
        (by fperm hmPFull)
      c0fg; refine lrat_wp_load_array_u64 (scr + 80#64) 0 (by simp) hmOutP (by dsimp [Arg.val]) ?_
      c0fg; refine lrat_wp_load_array_u64 (scr + 80#64) 1 (by simp) hmOutP (by dsimp [Arg.val]) ?_
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; c0fg
      have hmStamp : (array (t := i64) clBuf clWsP ⋆ (array (t := i32) (scr + 128#64) v2tWs2 ⋆
          (array (t := i64) markPtr markWs ⋆ (array (t := i64) (scr + 80#64) [o0p, o1p] ⋆
          region (scr + 96#64) 32 ⋆ region (scr + BitVec.ofNat 64 swBv.toNat)
          (remScr - swBv.toNat) ⋆ array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix))))
          mP := by fperm hmOutP
      have hci1Nat : (ciBv + 1#64).toNat = ciBv.toNat + 1 :=
        lrat_bv64_succ hciLt (lrat_dim_lt64 hncB)
      have hci1Lt32 : ciBv.toNat + 1 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hciLt) (lrat_dim_lt32 hncB)
      have hstampEq : (ciBv + 1, ()).fst = BitVec.ofNat 64 (ciBv.toNat + 1) := by
        dsimp only; apply BitVec.eq_of_toNat_eq
        change (ciBv + 1#64).toNat = (BitVec.ofNat 64 (ciBv.toNat + 1)).toNat
        rw [hci1Nat, bv64_ofNat_toNat_of_lt (Nat.lt_trans hci1Lt32 (by decide))]
      have hclBufEq' : _ = clBuf := hclBufEq
      have hmarkPtrEq' := hmarkPtrEq; dsimp only [scr, wl] at hmarkPtrEq'
      rw [← hclBufEq', ← hmarkPtrEq'] at hmStamp
      refine wp_lrat_stamp_clause_loop (clWs := clWsP) (stamp := ciBv.toNat + 1) hmvB htotND32
        hv2tOk (by rw [hclPL, hclL]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hclBufFit)
        ho0p hnClLeP hclLits (lrat_parseClause_lit_bounds hparseCl) hstampEq (Nat.succ_pos _)
        hci1Lt32 (by simpa [Nat.add_sub_cancel] using hmarkBnd) hmStamp
        fun markWs' mSt hmark'L hmarkOk' hmSt' => ?_
      erw [hclBufEq', hmarkPtrEq'] at hmSt'
      change (array (t := i64) clBuf clWsP ⋆ (array (t := i32) (scr + 128#64) v2tWs2 ⋆
          (array (t := i64) markPtr markWs' ⋆ _))) mSt at hmSt'
      have hfactPtrEq : workPtr + BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat
          c.header).factOff = workPtr + BitVec.ofNat 64 wl.factOff := rfl
      obtain ⟨hmPrem, hmMk, hmBf⟩ := lrat_mark_prem_mem_split (hm := hmSt')
      rw [← hfactPtrEq] at hmPrem
      have hret0St : Q (0#64, ()) mSt := hret0Carv v2tWs2 markWs' [o0p, o1p] clWsP mSt
        (hv2t2L.trans hv2t1L) (hmark'L.trans hmark0L.symm) hout0L.symm (hclPL.trans hclL)
        (by fperm hmSt')
      refine wp_lrat_prem_mark_loop hRd32 (d := d) (litMap := litMap) (cl := cl) (kCheck := _)
        (kNext := .let_ (Op.mk (.add i64) (Arg.var ciBv, Arg.imm 1, ()))
          fun ci1 => .jump Jci (Arg.var o1p, Arg.var ci1.fst, ()))
        hcertFit hstepPtrW hstep4 hpremBnd' hpremSz (congrArg UInt32.toBitVec hnpEq) hnPrem32
        hpremsAt hresPrems hnStepsLeFact htotND32 (by
          rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotND32]) hmPrem hret0St
        (fun hentCl => by
            c0fg; refine ihCi (o1p, ciBv + 1#64, ()) mSt
              (by dsimp only; rw [hci1Nat]; exact Nat.sub_lt_sub_left hciLt (Nat.lt_succ_self _))
              ⟨hci1Nat ▸ hciLt, nxtIdx, cnfAcc.add cl, [o0p, o1p], markWs', clWsP, hnxtLe, ho1p,
                rfl, hmark'L, hclPL.trans hclL, by rw [hci1Nat]; exact hmarkOk'.1, by
                  rw [hpcInv, lrat_sub_eq_succ hciLt,
                    hci1Nat, parseClauses_succ_of_parseClause hparseCl], fun cl' hcl' => by
                  rw [cnf_add_clauses_toList, List.mem_append, List.mem_singleton] at hcl'
                  rcases hcl' with hprev | rfl; exact hcnfEnt cl' hprev; exact hentCl,
                (by fperm hmSt')⟩)
        (fun Jent et ftidBv he0 hftLt _hftMem hJent => wp_lrat_entails_mark (ph := ph) (ch := ch)
          (totNBv := BitVec.ofNat 32 d.nNodes) (stampBv := (ciBv + 1, ()).fst) (markPtrC := _)
          hctx hdag hcf rfl rfl rfl hnodeBoundEq hcertFit hmarkPtrEq' hmark'L hmarkOk' hstampEq he0
          hftLt hmMk hmBf (fun JsEx p1 pBase nCh nr hp0 hnr ha0 ha1 hc hBs hEx =>
            wp_lrat_mode_loop hRd32 hctx hdag rfl rfl rfl hnodeBoundEq hmarkPtrEq' hmark'L hmarkOk'
              hstampEq hftLt hp0 hnr ha0 ha1 hc hBs hmMk hmBf hEx) hJent)
    · have hciEqNc : ciBv.toNat = nc := Nat.le_antisymm hciLe (Nat.le_of_not_lt (hncMod64 ▸ hc))
      rw [hciEqNc, Nat.sub_self] at hpcInv
      have hmRe := lrat_uncarve_mark_scratch (certPtr := certPtr) (cert := cert) (Rfix := Rfix)
        (hdrWs := hdrWs) (clWs := clWs) (m' := mL)
        (by dsimp only [markPtr, clBuf] at hmL ⊢; fperm hmL)
        hswLeRem hswGe256 hscrFit rfl houtL
        (hv2t2L.trans (hv2t1L.trans hv2t0L)) hmarkL (hclL.trans hcl0L) hv2tMkLe hdiv8
        rfl rfl
      have hmWorkL : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl remScr ws ⋆ F) mL := by
        rw [hscrSplit] at hmRe; exact uncarve80 mL (by fperm hmRe)
      have hmSkip : (bytes dimPtr dimBytes ⋆ (RdimRest ⋆ region scr remScr ⋆ Rfix)) mL := by
        rw [hcertDimEq] at hmRe; fperm hmRe
      have hdimLenBv : BitVec.setWidth 64 a3.toBitVec = BitVec.ofNat 64 dimBytes.length := by
        rw [hsw32Eq a3, hdimBLen]
      have hlratLenBv : BitVec.setWidth 64 a5.toBitVec = BitVec.ofNat 64 lratBytes.length := by
        rw [hsw32Eq a5, hlratBLen]
      have hlratAux : c.header.layout.auxOff + a4.toNat + a5.toNat ≤ cert.length :=
        Nat.add_assoc .. ▸ Nat.le_trans
          (Nat.add_le_add_left (Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hlratOffLe hlratLenLe) _)
          hauxEndBnd
      c0fg; exact wp_lrat_tail_check hSkip hLrat rfl hswLeRem hscrFit hcertFit hdimPtrEq hlratPtrEq
        rfl rfl hdimEndEq hdimLenBv hlratLenBv hdimAux hlratAux hdisjDL hdimFit hlratFit hcurLe
        hphDim hpcInv hsubArgs hdecLm hv2tOk.2.1 hdimAuxEq hcnfEnt hmSkip hmWorkL hQ
#assert_std3 cpc_lrat_formula_entails_cl_wp
#assert_std3 cpc_check_sub_lrat_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
