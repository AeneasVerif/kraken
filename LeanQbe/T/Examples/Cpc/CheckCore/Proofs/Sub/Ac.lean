/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Shared `AC01` Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.Ac`)

FrameCalc WP soundness proofs (`<= std3`, `set_option framecalc.check true`) for
`cpc_ac_match_rpn` and `cpc_check_sub_ac` in `Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Pure Arithmetic, BitVec, & `AC` RPN Stack Lemmas -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem wp_let_tail1 {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k1, a = k1 → wp Γ Q X (f k1) m) : wp Γ Q X (f a) m := h a rfl

private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl

private theorem wp_ld_st64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p v : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 8 ≤ 128)
    (hsl : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := wp_load_state_u64 off hm ha ho hsl hk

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
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk

private theorem nat_pos_of_bv64_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

private theorem bv64_add_of_le {a b : BitVec 64} {A B : Nat}
    (ha : a.toNat ≤ A) (hb : b.toNat ≤ B) (h : A + B < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat :=
  (BitVec.toNat_add a b).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) h))

private theorem bv64_shl2_of_lt {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * x.toNat := by
  change (x <<< (2 : Nat)).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv64_add_const_shl2 (k : Nat) (x : BitVec 64) (hx : 4 * (k + x.toNat) < 2 ^ 64) :
    ((BitVec.ofNat 64 k + x) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (k + x.toNat) := by
  have hsum : k + x.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (d_true rfl)) hx
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right k _) hsum
  have hadd : (BitVec.ofNat 64 k + x).toNat = k + x.toNat := by
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt hk64, Nat.mod_eq_of_lt hsum]
  rw [bv64_shl2_of_lt (hadd ▸ hx), hadd]

private theorem u32_stk_addr_ac (base : BitVec 64) (idx : Val i64) (h : 4 * idx.toNat < 2 ^ 64) :
    base + idx * (4 : Val i64) = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  change base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat)
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    bv64_ofNat_toNat_of_lt h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv64_sub1_add_ac {x : Val i64} (k : Nat)
    (hx : 0 < x.toNat) (hk : x.toNat - 1 + k < 2 ^ 64) :
    ((x - (1 : Val i64)) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k := by
  change ((x - 1#64) + BitVec.ofNat 64 k).toNat = x.toNat - 1 + k
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left k _) hk
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx)),
    show (1#64 : BitVec 64).toNat = 1 from rfl, bv64_ofNat_toNat_of_lt hk64, Nat.mod_eq_of_lt hk]

private theorem off_mul4_add4_le {off n k len : Nat} (hbnd : off + 4 * n ≤ len) (hk : k < n) :
    off + 4 * k + 4 ≤ len :=
  Nat.add_assoc off (4 * k) 4 ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_succ 4 k ▸ Nat.mul_le_mul_left 4 hk) off) hbnd

private theorem sub1_lt_of_pos_le {a b : Nat} (hp : 0 < a) (hle : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt hp Nat.zero_lt_one) hle

private theorem mul4_div4_add {s p : Nat} (h4 : s % 4 = 0) : s + 4 * p = 4 * (s / 4 + p) := by
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]

private theorem step_arg_rd_bnd {b nP nA k len : Nat} (hk : k < nA)
    (hend : 4 * (b + 4 + nP + nA) ≤ len) : 4 * (b + (4 + nP + k)) + 4 ≤ len := by
  rw [← Nat.mul_succ,
    show (b + (4 + nP + k)).succ = b + 4 + nP + (k + 1) by
      simp only [Nat.succ_eq_add_one, Nat.add_assoc]]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk (b + 4 + nP))) hend

private theorem scrBase_fit {workPtr workLen : BitVec 64} {scrOff : Nat}
    (hfit : workPtr.toNat + workLen.toNat < 2 ^ 64) (hle : scrOff ≤ workLen.toNat) :
    (workPtr + BitVec.ofNat 64 scrOff).toNat + (workLen.toNat - scrOff) < 2 ^ 64 := by
  have hscrLt : scrOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle workLen.isLt
  have haddLt : workPtr.toNat + scrOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hfit
  rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt hscrLt, Nat.mod_eq_of_lt haddLt,
    Nat.add_assoc, Nat.add_sub_of_le hle]
  exact hfit

private theorem ac_rawSw_nat {workLen : BitVec 64} {scrOff : Nat} (hle : scrOff ≤ workLen.toNat) :
    (((workLen - BitVec.ofNat 64 scrOff) >>> (4 : Nat)) <<< (4 : Nat)).toNat =
      ((workLen.toNat - scrOff) / 16) * 16 := by
  have hltScr : scrOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle workLen.isLt
  have hsub : (workLen - BitVec.ofNat 64 scrOff).toNat = workLen.toNat - scrOff := by
    rw [BitVec.toNat_sub_of_le
        (BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hltScr]; exact hle)),
      bv64_ofNat_toNat_of_lt hltScr]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 16)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt))

private noncomputable def acEvalList {α : Type}
    (ctx : Lean.Grind.AC.Context α) (toks : List (BitVec 32)) (stk : List α) : List α :=
  toks.foldl (fun s tok => AC.rpnStepK ctx tok.toNat s) stk

private theorem rpnLoopK_eq_acEvalList {α : Type} (ctx : Lean.Grind.AC.Context α) :
    ∀ (toks : List (BitVec 32)) (extra : Nat) (stk : List α),
      AC.rpnLoopK ctx toks.length (AC.stream32 toks + 2 ^ (32 * toks.length) * extra) stk =
        match acEvalList ctx toks stk with
        | [] => Lean.Grind.AC.Var.denote ctx 0
        | top :: _ => top
  | [], _, stk => by cases stk <;> rfl
  | tok :: rest, extra, stk => by
    have hhead : AC.stream32 (tok :: rest) + 2 ^ (32 * (tok :: rest).length) * extra =
        tok.toNat + 4294967296 * (AC.stream32 rest + 2 ^ (32 * rest.length) * extra) := by
      simp only [AC.stream32, Common.stream32, List.length_cons]
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by
            rw [Nat.mul_succ, Nat.add_comm],
        Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    change AC.rpnLoopK ctx rest.length (AC.drop32 _) (AC.rpnStepK ctx (AC.w32 _) stk) = _
    rw [hhead, AC.w32_add_mul32 _ _ tok.isLt, AC.drop32_add_mul32 _ _ tok.isLt]
    exact rpnLoopK_eq_acEvalList ctx rest extra (AC.rpnStepK ctx tok.toNat stk)

private def AcStackSem (d : DagView) (acOp : UInt16) (vmapTids : List UInt32)
    (toks : List (BitVec 32)) (targetTid sp rpos : Nat) (stkWs : List (BitVec 32)) : Prop :=
  ∀ {α : Type} (ctx : Lean.Grind.AC.Context α) (val : Nat → α),
    IsAcBinHom d acOp ctx.op val →
    (∀ v < vmapTids.length, Lean.Grind.AC.Var.denote ctx v = val (vmapTids.getD v 0).toNat) →
    acEvalList ctx (toks.drop rpos) (((stkWs.take sp).map fun w => val w.toNat).reverse) =
      [val targetTid]

private theorem acRpnMatchesDag_of_sem_zero {d : DagView} {acOp : UInt16} {vmapTids : List UInt32}
    {toks : List (BitVec 32)} {targetTid : Nat} {stkWs : List (BitVec 32)}
    (hlen : 1 ≤ toks.length) (hsem : AcStackSem d acOp vmapTids toks targetTid 0 0 stkWs) :
    AcRpnMatchesDag d acOp vmapTids toks targetTid := by
  refine ⟨hlen, fun ctx val hhom hvars extra => ?_⟩
  rw [rpnLoopK_eq_acEvalList]
  have h0 := hsem ctx val hhom hvars
  simp only [List.drop_zero, List.take_zero, List.map_nil, List.reverse_nil] at h0
  rw [h0]

/-! ## 2. `cpc_ac_match_rpn` WP Soundness -/

private def AcLoopInv (d : DagView) (acOp : UInt16) (vmapTids : List UInt32)
    (toks : List (BitVec 32)) (targetTid cap : Nat)
    (stkBase : BitVec 64) (Rframe : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop :=
  fun q ml =>
    ∃ stkWs : List (BitVec 32),
      stkWs.length = cap ∧ q.1.toNat ≤ cap ∧ q.2.1.toNat ≤ toks.length ∧
      (∀ k (hk : k < stkWs.length), k < q.1.toNat → (stkWs[k]'hk).toNat < d.nNodes) ∧
      AcStackSem d acOp vmapTids toks targetTid q.1.toNat q.2.1.toNat stkWs ∧
      (array (t := i32) stkBase stkWs ⋆ Rframe) ml

private theorem acStackSem_step_var {d : DagView} {acOp : UInt16} {nVars : Nat}
    {cert : List UInt8} {vmapOff : Nat} {toks : List (BitVec 32)}
    {targetTid sp rpos : Nat} {stkWs : List (BitVec 32)}
    (hsp : sp < stkWs.length) (hrpos : rpos < toks.length)
    (htokLt31 : (toks[rpos]'hrpos).toNat < 2147483648)
    (htokLtNv : (toks[rpos]'hrpos).toNat < nVars)
    (hvEq : auxRd32 cert (vmapOff + 4 * (1 + (toks[rpos]'hrpos).toNat)) =
      BitVec.setWidth 64 (stkWs[sp]'hsp))
    (hsem : AcStackSem d acOp (auxVmapTids (cert.drop vmapOff) 0 nVars)
      toks targetTid (sp + 1) (rpos + 1) stkWs) :
    AcStackSem d acOp (auxVmapTids (cert.drop vmapOff) 0 nVars)
      toks targetTid sp rpos stkWs := by
  intro α ctx val hhom hvars
  have hvmapLen : (auxVmapTids (cert.drop vmapOff) 0 nVars).length = nVars := by
    simp [auxVmapTids]
  have hvmapGet :
      ((auxVmapTids (cert.drop vmapOff) 0 nVars).getD (toks[rpos]'hrpos).toNat 0).toNat =
        (stkWs[sp]'hsp).toNat := by
    dsimp only [auxVmapTids]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range htokLtNv]
    dsimp only [Option.map, Option.getD]
    rw [Nat.add_zero, auxRd32_drop, hvEq, bv32_setWidth64_toNat,
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt (stkWs[sp]'hsp).isLt]
  have hblt : Nat.blt (toks[rpos]'hrpos).toNat 2147483648 = true := Nat.blt_eq.mpr htokLt31
  have hrpn : ∀ rest : List α,
      AC.rpnStepK ctx (toks[rpos]'hrpos).toNat rest = val (stkWs[sp]'hsp).toNat :: rest := by
    intro rest; unfold AC.rpnStepK; rw [hblt]; dsimp only
    rw [hvars _ (by rw [hvmapLen]; exact htokLtNv), hvmapGet]
  have hE := hsem ctx val hhom hvars
  rw [List.drop_eq_getElem_cons hrpos]
  dsimp only [acEvalList, List.foldl_cons]
  rw [hrpn, ← cpc_stackVals_pop (fun w => val w.toNat) stkWs hsp]
  exact hE

private theorem acStackSem_step_bin {d : DagView} {acOp : UInt16} {vmapTids : List UInt32}
    {toks : List (BitVec 32)} {targetTid sp rpos : Nat} {stkWs : List (BitVec 32)}
    {c0 c1 : UInt32} (hsp2 : sp + 1 < stkWs.length) (hrpos : rpos < toks.length)
    (htidLt : (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat < d.nNodes)
    (htokEq : (toks[rpos]'hrpos).toNat = 2147483648)
    (hsub : subBinChildren? d (stkWs[sp]'(Nat.lt_of_succ_lt hsp2)).toNat acOp = some (c0, c1))
    (hsem : AcStackSem d acOp vmapTids toks targetTid (sp + 1) (rpos + 1) stkWs) :
    AcStackSem d acOp vmapTids toks targetTid (sp + 2) rpos
      ((stkWs.set sp c0.toBitVec).set (sp + 1) c1.toBitVec) := by
  intro α ctx val hhom hvars
  have hE := hsem ctx val hhom hvars
  rw [List.drop_eq_getElem_cons hrpos]; dsimp only [acEvalList, List.foldl_cons]
  rw [htokEq, cpc_list_take_set_pair stkWs c0.toBitVec c1.toBitVec hsp2, List.map_append]
  simp only [List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, UInt32.toNat_toBitVec]
  have hrpn : ∀ (a b : α) (rest : List α),
      AC.rpnStepK ctx 2147483648 (b :: a :: rest) = ctx.op a b :: rest := fun _ _ _ => rfl
  rw [hrpn, ← hhom _ htidLt c0 c1 hsub,
    ← cpc_stackVals_pop (fun w => val w.toNat) stkWs (Nat.lt_of_succ_lt hsp2)]
  exact hE

private c0_subexpr_slice! acMatchSlice from cpc_ac_match_rpn_body at []
  cut [kExit at [to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, body 0],
       kVar at [to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, entry, to_jnz, jnzT,
         to_jnz, jnzT, after_call "cpc_aux_rd32", to_group, entry, to_jnz, jnzT],
       kBin at [to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_group, entry, to_jnz, jnzT,
         to_jnz, jnzT, after_call "cpc_aux_rd32", to_group, entry, to_jnz, jnzF]]

public theorem cpc_ac_match_rpn_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcAcMatchRpnSpec xs m Q X → Func.wp Γ cpc_ac_match_rpn_body xs m Q X := by
  rintro ⟨workPtr, rpnPtr, nToks, vmapPtr, nvAndOp, targetTid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, ws, rpnOff, vmapOff, toks, F,
     hctx, hworkFit, hwlLe, hstEq, _hnvPos, hnVarsLe, hacOpLt, hacNeDt, htargetLt,
     hrpnPtr, htoksLen, hrpnBnd, hrpnBytes, hvmapPtr, hvmapBnd, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let cap := remScr / 4
  let stkBase := workPtr + BitVec.ofNat 64 wl.scratchOff
  have hws := cpc_workScratch_setup hctx hwlLe hstEq; dsimp only at hws
  rcases hws with ⟨_, hstIn0, hstCert, hstWLen, _, hstScr, _, _, hremLt64, hcapBv, _⟩
  have h4capLe : 4 * cap ≤ remScr := Nat.mul_div_le remScr 4
  have hremLe64 : remScr ≤ 2 ^ 64 := Nat.le_of_lt hremLt64
  obtain ⟨stkWs0, hstk0Len, hmCarved⟩ := cpcWork_carve_scratch32 h4capLe hremLe64 hm
  let Rrest := cpcWorkRestFrame in0Ptr certPtr workPtr in0 cert wl remScr cap ws F
  obtain ⟨_, hmSt⟩ := cpcWorkRestFrame_state hmCarved
  have hret0 : ∀ (stkWs' : List (BitVec 32)) (m' : Mem 64), stkWs'.length = cap →
      (array (t := i32) stkBase stkWs' ⋆ Rrest) m' → Q (0#64, ()) m' :=
    fun stkWs' m' hlen' hm' => hQ 0#64 m' (Or.inl rfl)
      (cpcWork_restore_scratch32 h4capLe hremLe64 hlen' hm') (fun h => absurd h (by decide))
  have hacOp32 : (BitVec.setWidth 32 (nvAndOp >>> 32)).toNat = (nvAndOp >>> 32).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hacOpLt (d_true rfl))]
  have hacOpNeU16 : UInt16.ofNat (nvAndOp >>> 32).toNat ≠ NodeOp.dtTester.toUInt16 := fun h =>
    hacNeDt (by
      have h1 := congrArg UInt16.toNat h
      rwa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hacOpLt] at h1)
  have h4capLt64 : 4 * cap < 2 ^ 64 := Nat.lt_of_le_of_lt h4capLe hremLt64
  fsplit_wp acMatchSlice_eq
  refine wp_let_tail3 fun kExit kVar kBin hkExit hkVar hkBin => ?_
  unfold acMatchSlice
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; rw [hstIn0, hstCert]; fguard_ok herr0 => hnNz
  have hnPos : 1 ≤ toks.length := htoksLen ▸ nat_pos_of_bv64_ne0 hnNz
  fsteps_straight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  fsteps_straight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstWLen, hstScr]; fguard_ok herr0 => hcapGe4B
  have hcapGe4 : 4 ≤ cap := by
    have hcapE : ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat = cap := hcapBv
    exact hcapE ▸ hcapGe4B
  fsteps_straight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstScr]
  refine wp_store_array32 (i := 0) hmCarved (by dsimp only [Arg.val]; simp)
    (hstk0Len ▸ Nat.lt_of_lt_of_le (d_true rfl) hcapGe4) fun mInit hmInit => ?_
  fsteps_straight
  let LoopInv := AcLoopInv ⟨p, c⟩ (UInt16.ofNat (nvAndOp >>> 32).toNat)
    (auxVmapTids (cert.drop vmapOff) 0 (nvAndOp &&& 0xFFFFFFFF#64).toNat)
    toks targetTid.toNat cap stkBase Rrest
  refine wp_loop_inv (ts := [i64, i64]) LoopInv (fun q _ => q.2.1.toNat)
    (fun _ hJloop => by
      fsteps_straight
      refine hJloop (1#64, nToks, ()) mInit ⟨stkWs0.set 0 targetTid, by simp [hstk0Len],
        Nat.le_trans (d_true rfl) hcapGe4, Nat.le_of_eq htoksLen.symm,
        fun k _ hlt => ?_, ?_, hmInit⟩
      · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
        subst hk0; simp only [List.getElem_set_self]; exact htargetLt
      · intro α ctx val _ _
        rw [show (1#64 : BitVec 64).toNat = 1 from rfl, ← htoksLen, List.drop_length,
          cpc_list_take_set_self stkWs0 targetTid
            (hstk0Len ▸ Nat.lt_of_lt_of_le (d_true rfl) hcapGe4)]
        rfl)
    (fun _ q ml ⟨stkWs, hstkLen, hspLe, hrposLe, hstkOk, hsem, hml⟩ ih => ?_)
  let sp := q.1; let rpos := q.2.1; dsimp only [Blocks.get_here]
  refine wp_join0_same (sp = 0#64 ∨ rpos = 0#64) (fun _ _ => ?_) (fun _ hJexit => ?_)
  · dsimp only [Blocks.get_here]; rw [← hkExit]
    fguard_split hsp0 =>
      fguard_split hrpos0 =>
        have hsem0 : AcStackSem ⟨p, c⟩ (UInt16.ofNat (nvAndOp >>> 32).toNat)
            (auxVmapTids (cert.drop vmapOff) 0 (nvAndOp &&& 0xFFFFFFFF#64).toNat)
            toks targetTid.toNat 0 0 stkWs := by
          rwa [hsp0, hrpos0] at hsem
        exact hQ 1#64 ml (Or.inr rfl) (cpcWork_restore_scratch32 h4capLe hremLe64 hstkLen hml)
          (fun _ => acRpnMatchesDag_of_sem_zero hnPos hsem0)
      fsteps_straight; exact hret0 stkWs ml hstkLen hml
    fsteps_straight; exact hret0 stkWs ml hstkLen hml
  · fguard_split hspPos hsp0B
    · fguard_split hrposPos hrpos0B
      · have hsp'Nat := cpc_bv64_sub1_toNat hspPos
        have hrpos'Nat := cpc_bv64_sub1_toNat hrposPos
        have hsp'Lt : (sp - (1 : Val i64)).toNat < stkWs.length :=
          hsp'Nat.symm ▸ hstkLen.symm ▸ sub1_lt_of_pos_le hspPos hspLe
        have hrpos'Lt : (rpos - (1 : Val i64)).toNat < toks.length :=
          hrpos'Nat.symm ▸ sub1_lt_of_pos_le hrposPos hrposLe
        have hsp'Succ : (sp - (1 : Val i64)).toNat + 1 = sp.toNat :=
          hsp'Nat.symm ▸ Nat.sub_add_cancel hspPos
        have hrpos'Succ : (rpos - (1 : Val i64)).toNat + 1 = rpos.toNat :=
          hrpos'Nat.symm ▸ Nat.sub_add_cancel hrposPos
        have htidLt :
            (stkWs[(sp - (1 : Val i64)).toNat]'hsp'Lt).toNat < (⟨p, c⟩ : DagView).nNodes :=
          hstkOk _ hsp'Lt (hsp'Nat.symm ▸ Nat.sub_lt hspPos Nat.zero_lt_one)
        have hsp'4Lt64 : 4 * (sp - (1 : Val i64)).toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_lt (hstkLen ▸ hsp'Lt))) h4capLt64
        fsteps_straight
        refine wp_load_array32 hml
          (by dsimp only [Arg.val]; exact u32_stk_addr_ac _ _ hsp'4Lt64) hsp'Lt ?_
        have hrpos4Lt64 : 4 * (rpos - (1 : Val i64)).toNat < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrpos'Lt (d_true rfl))
            (Nat.le_trans (Nat.le_add_left _ rpnOff)
              (Nat.le_of_lt (Nat.lt_of_le_of_lt hrpnBnd (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
                hcertFit))))
        have hrposShl := bv64_shl2_of_lt hrpos4Lt64
        obtain ⟨RdagL, hmDagL⟩ := cpcWorkRestFrame_dag hml
        have hmCertL : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ RdagL)) ml := by fperm hmDagL
        fsteps_straight
        refine wp_call_aux_rd32_at hAux32 rpnOff hmCertL hrpnPtr hcertFit
          (by dsimp only [Arg.val]; rw [hrposShl]; exact off_mul4_add4_le hrpnBnd hrpos'Lt) ?_
        dsimp only [Arg.val]; rw [hrposShl, auxRd32_slice_i32 hrpnBnd hrpnBytes hrpos'Lt]
        have htok64Nat :
            (BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)).toNat =
              (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat :=
          bv32_setWidth64_toNat _
        fsteps_straight
        refine wp_join_group (fun qN mNext => LoopInv (qN.1, rpos - (1 : Val i64), ()) mNext)
          (fun _ qN mNext hNext => by
            dsimp only [Blocks.get_here]; fsteps_straight
            exact ih (qN.1, rpos - (1 : Val i64), ()) mNext
              (by dsimp only; rw [hrpos'Nat]; exact Nat.sub_lt hrposPos Nat.zero_lt_one) hNext)
          (fun _ hJnext => ?_)
        fguard_split htokLt31B _
        · rw [← hkVar]
          have htokLt31 : (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat < 2147483648 := by
            rwa [bv32_setWidth64_toNat] at htokLt31B
          fguard_ok (hret0 stkWs ml hstkLen hml) => htokLtNvB
          have htokLtNv : (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat <
              (nvAndOp &&& 0xFFFFFFFF#64).toNat := by rwa [bv32_setWidth64_toNat] at htokLtNvB
          have hvmapIdx : (((1 : Val i64) +
              BitVec.setWidth 64 (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)) <<<
                (OfNat.ofNat 2 : Nat)).toNat =
              4 * (1 + (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat) := by
            have h4lt : 4 * (1 + (BitVec.setWidth 64
                (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt)).toNat) < 2 ^ 64 := by
              rw [htok64Nat]
              exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
                (Nat.add_lt_add_left htokLt31 1) (d_true rfl)) (d_true rfl)
            have h := bv64_add_const_shl2 1 _ h4lt
            rwa [htok64Nat] at h
          fsteps_straight
          refine wp_call_aux_rd32_at hAux32 vmapOff hmCertL hvmapPtr hcertFit
            (by dsimp only [Arg.val]; rw [hvmapIdx]
                exact off_mul4_add4_le hvmapBnd (Nat.add_lt_add_left htokLtNv 1)) ?_
          dsimp only [Arg.val]; rw [hvmapIdx]
          fguard_ok (hret0 stkWs ml hstkLen hml) => hvEq
          fsteps_straight
          refine hJnext (sp - (1 : Val i64), ()) ml ⟨stkWs, hstkLen,
            Nat.le_of_lt (hstkLen ▸ hsp'Lt), Nat.le_of_lt hrpos'Lt,
            fun k hk hlt => hstkOk k hk (Nat.lt_trans hlt (hsp'Nat.symm ▸
              Nat.sub_lt hspPos Nat.zero_lt_one)), ?_, hml⟩
          rw [← hsp'Succ, ← hrpos'Succ] at hsem
          exact acStackSem_step_var hsp'Lt hrpos'Lt htokLt31 htokLtNv hvEq hsem
        · rw [← hkBin]
          fguard_split htokOpB _
          · have htokOp : (toks[(rpos - (1 : Val i64)).toNat]'hrpos'Lt).toNat = 2147483648 := by
              have h1 := congrArg BitVec.toNat htokOpB; rwa [bv32_setWidth64_toNat] at h1
            refine wp_call_bin_children_ctx hBin hctx hmDagL rfl rfl htidLt rfl
              (by dsimp only [Arg.val]; rw [hacOp32, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hacOpLt])
              hacOpNeU16 fun pq hpq => ?_
            fguard_ok (hret0 stkWs ml hstkLen hml) => habGoodB
            rcases hpq habGoodB with ⟨c0, c1, hbinEq, habLo, habHi64, hc0Lt, hc1Lt⟩
            have habHi : BitVec.setWidth 32 (pq >>> (32 : Nat)) = c1.toBitVec :=
              BitVec.ushiftRight_eq' pq 32#64 ▸ habHi64
            fguard_ok (hret0 stkWs ml hstkLen hml) => hsp2CapB
            have hcapLt62 : cap < 2 ^ 62 :=
              (Nat.div_lt_iff_lt_mul (d_true rfl : 0 < 4)).mpr hremLt64
            have hsp2Lt64 : sp.toNat - 1 + 2 < 2 ^ 64 :=
              Nat.lt_trans (Nat.add_lt_add_right
                (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) hspLe) hcapLt62) 2) (d_true rfl)
            have hsp'2 := bv64_sub1_add_ac 2 hspPos hsp2Lt64
            have hsp2Cap : (sp - (1 : Val i64)).toNat + 2 ≤ cap := by
              have hcapE : ((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (2 : Nat)).toNat = cap :=
                hcapBv
              change ((sp - (1 : Val i64)) + 2#64).toNat ≤ _ at hsp2CapB
              rw [hcapE, hsp'2] at hsp2CapB; rwa [hsp'Nat]
            have hsp1Lt : (sp - (1 : Val i64)).toNat + 1 < stkWs.length :=
              hstkLen.symm ▸ Nat.lt_of_succ_le hsp2Cap
            have hsp1Add : ((sp - (1 : Val i64)) + (1 : Val i64)).toNat =
                (sp - (1 : Val i64)).toNat + 1 := by
              have h2 := bv64_sub1_add_ac 1 hspPos
                (Nat.lt_trans (Nat.add_lt_add_left (d_true rfl) _) hsp2Lt64)
              rwa [← hsp'Nat] at h2
            have hsp1_4Lt64 : 4 * ((sp - (1 : Val i64)) + (1 : Val i64)).toNat < 2 ^ 64 := by
              rw [hsp1Add]
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_lt (hstkLen ▸ hsp1Lt)))
                h4capLt64
            fsteps_straight; rw [habLo]
            refine wp_store_array32 hml
              (by dsimp only [Arg.val]; exact u32_stk_addr_ac _ _ hsp'4Lt64) hsp'Lt
              fun m1 hm1 => ?_
            fsteps_straight; rw [habHi]
            refine wp_store_array32 hm1
              (by dsimp only [Arg.val]
                  rw [u32_stk_addr_ac _ ((sp - (1 : Val i64)) + (1 : Val i64)) hsp1_4Lt64, hsp1Add])
              (by simp only [List.length_set]; exact hsp1Lt) fun m2 hm2 => ?_
            fsteps_straight
            refine hJnext ((sp - (1 : Val i64)) + 2#64, ()) m2
              ⟨(stkWs.set (sp - (1 : Val i64)).toNat c0.toBitVec).set
                 ((sp - (1 : Val i64)).toNat + 1) c1.toBitVec,
               by simp [hstkLen], by rw [hsp'2, ← hsp'Nat]; exact hsp2Cap,
               Nat.le_of_lt hrpos'Lt, fun k hk hlt => ?_, ?_, hm2⟩
            · rw [hsp'2, ← hsp'Nat] at hlt
              by_cases hk1 : k = (sp - (1 : Val i64)).toNat + 1
              · subst hk1; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact hc1Lt
              · rw [List.getElem_set_ne (Ne.symm hk1)]
                by_cases hk0 : k = (sp - (1 : Val i64)).toNat
                · subst hk0; simp only [List.getElem_set_self, UInt32.toNat_toBitVec]; exact hc0Lt
                · rw [List.getElem_set_ne (Ne.symm hk0)]
                  have hkLtSp : k < sp.toNat :=
                    hsp'Succ ▸ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hk1
                  exact hstkOk k (by simpa using hk) hkLtSp
            · rw [hsp'2, ← hsp'Nat]; rw [← hsp'Succ, ← hrpos'Succ] at hsem
              exact acStackSem_step_bin hsp1Lt hrpos'Lt htidLt htokOp hbinEq hsem
          · fsteps_straight; exact hret0 stkWs ml hstkLen hml
      · fsteps_straight
        exact hJexit (Or.inr (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hrpos0B)))
    · fsteps_straight
      exact hJexit (Or.inl (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hsp0B)))

#assert_std3 cpc_ac_match_rpn_wp

/-! ## 3. `cpc_check_sub_ac` Pure Helpers & WP Soundness -/

private theorem acOpSortOkB_op_bounds {acOp : UInt32} {acFlags : Nat} {σ : SmtSort}
    {modeFlags : BitVec 64} (h : acOpSortOkB acOp acFlags σ modeFlags = true) :
    acOp.toNat < 2 ^ 16 ∧ acOp.toNat ≠ NodeOp.dtTester.toUInt16.toNat := by
  unfold acOpSortOkB at h; dsimp only at h
  by_cases h4 : acFlags ≥ 4; · simp [h4] at h
  simp only [h4, ↓reduceIte] at h
  by_cases c1 : (acOp.toNat == NodeOp.and.toUInt16.toNat ||
      acOp.toNat == NodeOp.or.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c1
    rcases c1 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c2 : (acOp.toNat == NodeOp.xor.toUInt16.toNat) = true
  · rw [beq_iff_eq.mp c2]; decide
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c3 : (acOp.toNat == NodeOp.intAdd.toUInt16.toNat ||
      acOp.toNat == NodeOp.intMul.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c3
    rcases c3 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c4 : (acOp.toNat == NodeOp.realAdd.toUInt16.toNat ||
      acOp.toNat == NodeOp.realMul.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c4
    rcases c4 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c5 : (acOp.toNat == NodeOp.bvand.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvor.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c5
    rcases c5 with h0 | h0 <;> (rw [h0]; decide)
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at h
  by_cases c6 : (acOp.toNat == NodeOp.bvxor.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvadd.toUInt16.toNat ||
      acOp.toNat == NodeOp.bvmul.toUInt16.toNat) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at c6
    rcases c6 with (h0 | h0) | h0 <;> (rw [h0]; decide)
  simp [c6] at h

private theorem sortPackMatches_disj_of_acSp {σ : SmtSort} {sp : BitVec 64}
    (hsp : sp = 0#64 ∨ sp = 0x0000000100000000#64 ∨ sp = 0x0000000200000000#64 ∨
      (sp >>> 32) = 3#64)
    (h : SortPackMatches σ sp) :
    (σ = .bool ∧ sp = 0#64) ∨
    (σ = .int ∧ sp = 0x0000000100000000#64) ∨
    (σ = .real ∧ sp = 0x0000000200000000#64) ∨
    (∃ w, σ = .bv w ∧ sp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w)) ∨
    (∃ u, σ = .usort u ∧ (sp >>> 32) = 5#64) ∨
    (∃ dt, σ = .dt dt ∧ (sp >>> 32) = 9#64) := by
  rcases hsp with h0 | h1 | h2 | h3
  · exact Or.inl ⟨h.1.mp h0, h0⟩
  · exact Or.inr (Or.inl ⟨h.2.1.mp h1, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.2.2.1.mp h2, h2⟩))
  · rcases h.2.2.2.2.1.mp h3 with ⟨w, hw1, hwM, hs, _⟩
    have hw32 : w < 2 ^ 32 := Nat.lt_trans hwM (show maxBvWidth < 2 ^ 32 from by decide)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hs, (h.2.2.2.1 w hw32).mpr ⟨hw1, hwM, hs⟩⟩)))

private theorem sortPackMatches_eq_of_acSp {σ₁ σ₂ : SmtSort} {sp : BitVec 64}
    (hsp : sp = 0#64 ∨ sp = 0x0000000100000000#64 ∨ sp = 0x0000000200000000#64 ∨
      (sp >>> 32) = 3#64)
    (h1 : SortPackMatches σ₁ sp) (h2 : SortPackMatches σ₂ sp) : σ₁ = σ₂ := by
  rcases hsp with h0 | h1s | h2s | h3
  · rw [h1.1.mp h0, h2.1.mp h0]
  · rw [h1.2.1.mp h1s, h2.2.1.mp h1s]
  · rw [h1.2.2.1.mp h2s, h2.2.2.1.mp h2s]
  · rcases h1.2.2.2.2.1.mp h3 with ⟨w1, _, _, hs1, hw1⟩
    rcases h2.2.2.2.2.1.mp h3 with ⟨w2, _, _, hs2, hw2⟩
    rw [hs1, hs2, ← hw1, hw2]

private theorem pack_nv_op_props {nVars : BitVec 64} {acOp : BitVec 32}
    (hnv : nVars.toNat < 2 ^ 32) :
    let pk := nVars ||| (BitVec.setWidth 64 acOp <<< 32)
    (pk &&& 0xFFFFFFFF#64).toNat = nVars.toNat ∧
    (pk >>> 32).toNat = acOp.toNat := by
  intro pk
  have hand : (nVars &&& (BitVec.setWidth 64 acOp <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have hf : nVars.getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hnv
          (Nat.pow_le_pow_right (d_true rfl) (Nat.le_of_not_lt hi)))
      rw [hf, Bool.false_and]
  have hsh : (BitVec.setWidth 64 acOp <<< 32).toNat = acOp.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right acOp.isLt (d_true rfl))]
  have htotLt : nVars.toNat + acOp.toNat * 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hnv _)
      (by rw [Nat.add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right (2 ^ 32) acOp.isLt)
  have htot : pk.toNat = nVars.toNat + acOp.toNat * 2 ^ 32 := by
    dsimp only [pk]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt htotLt]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_and, htot, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnv]
  · rw [BitVec.toNat_ushiftRight, htot, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (d_true rfl), Nat.div_eq_of_lt hnv, Nat.zero_add]

private theorem ac_step_arg_bounds {auxBytesVal : BitVec 32}
    {apOffBv apLenBv mapOffBv nVarsBv certPtr : BitVec 64} {auxOff : Nat}
    (hapOLeB : apOffBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal).toNat)
    (hapLLeB : apLenBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal - apOffBv).toNat)
    (hapLMod4B : (apLenBv &&& 3#64) = 0#64)
    (hapGe24 : 24 ≤ apLenBv.toNat)
    (hnvNzB : nVarsBv ≠ 0#64)
    (hnvMax : nVarsBv.toNat ≤ 0x04000000)
    (hmapOLeB : mapOffBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal).toNat)
    (hmapLLeB : ((1#64 + nVarsBv) <<< (2 : Nat)).toNat ≤
      (BitVec.setWidth 64 auxBytesVal - mapOffBv).toNat) :
    let auxB := auxBytesVal.toNat
    apOffBv.toNat ≤ auxB ∧ apLenBv.toNat ≤ auxB - apOffBv.toNat ∧
    apLenBv.toNat % 4 = 0 ∧ 24 ≤ apLenBv.toNat ∧
    1 ≤ nVarsBv.toNat ∧ nVarsBv.toNat ≤ 0x04000000 ∧
    mapOffBv.toNat ≤ auxB ∧ 4 * (1 + nVarsBv.toNat) ≤ auxB - mapOffBv.toNat ∧
    certPtr + BitVec.ofNat 64 auxOff + apOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat) ∧
    certPtr + BitVec.ofNat 64 auxOff + mapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + mapOffBv.toNat) := by
  intro auxB
  have hauxN : (BitVec.setWidth 64 auxBytesVal).toNat = auxB := bv32_setWidth64_toNat _
  have hapOLe : apOffBv.toNat ≤ auxB := by rwa [hauxN] at hapOLeB
  have hapLLe : apLenBv.toNat ≤ auxB - apOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hapOLeB), hauxN] at hapLLeB
  have hapLMod4 : apLenBv.toNat % 4 = 0 := by
    have h1 := congrArg BitVec.toNat hapLMod4B
    rwa [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1
  have hmapOLe : mapOffBv.toNat ≤ auxB := by rwa [hauxN] at hmapOLeB
  have hmapLLe : 4 * (1 + nVarsBv.toNat) ≤ auxB - mapOffBv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hmapOLeB), hauxN] at hmapLLeB
    have hsh := bv64_add_const_shl2 1 nVarsBv
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnvMax 1)) (d_true rfl))
    rwa [hsh] at hmapLLeB
  have heqOfNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  exact ⟨hapOLe, hapLLe, hapLMod4, hapGe24, nat_pos_of_bv64_ne0 hnvNzB, hnvMax, hmapOLe, hmapLLe,
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat apOffBv],
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat mapOffBv]⟩

private theorem ac_concl_eq_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {concl : Nat} {cnr : NodeRec}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hconclLt : concl < (⟨p, c⟩ : DagView).nNodes)
    (hcnr : (⟨p, c⟩ : DagView).nodeRec? concl = some cnr)
    (hcnrOpAr : (rawNodeRec in0 cert concl).op_ar = 0x0002000D#32) :
    cnr.ar = .inline2 ∧ cnr.op = NodeOp.eq.toUInt16 ∧
    cnr.a0.toNat < (⟨p, c⟩ : DagView).nNodes ∧ cnr.a1.toNat < (⟨p, c⟩ : DagView).nNodes ∧
    (rawNodeRec in0 cert concl).a0 = cnr.a0.toBitVec ∧
    (rawNodeRec in0 cert concl).a1 = cnr.a1.toBitVec := by
  have hbCnr := nodeRec_bounds_of_rawDagCtx hctx hconclLt hcnr
  rcases ((cpc_raw_op_ar_decode hbCnr.2.2.2.2.2.2.2.1 hbCnr.2.2.2.2.2.2.2.2.1).1
    NodeOp.eq.toUInt16 .inline2).mp hcnrOpAr with ⟨hcnrAr, hcnrOp⟩
  rcases hbCnr.2.2.2.2.2.2.2.2.2.2.2.2.1 hcnrAr with ⟨hbad, _⟩ | ⟨_, h0, h1⟩
  · rw [hcnrOp] at hbad; cases hbad
  · exact ⟨hcnrAr, hcnrOp, Nat.lt_trans h0 hconclLt, Nat.lt_trans h1 hconclLt,
      hbCnr.2.2.2.2.1, hbCnr.2.2.2.2.2.1⟩

private theorem ac_rpn_tok_bounds {certPtr apOffBv apLenBv : BitVec 64} {auxOff : Nat}
    {w4 w5 : BitVec 32} {psLen : Nat}
    (hapPtrEq : certPtr + BitVec.ofNat 64 auxOff + apOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat))
    (hps4 : 4 * psLen = apLenBv.toNat)
    (hnt0MaxB : (BitVec.setWidth 64 w4).toNat ≤ 0x04000000)
    (hnt0FitB : ((6#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat ≤ apLenBv.toNat) :
    w4.toNat ≤ 0x04000000 ∧ 6 + w4.toNat ≤ psLen ∧
    ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat = 4 * (5 + w4.toNat) ∧
    (certPtr + BitVec.ofNat 64 auxOff + apOffBv) +
      ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) + 4#64 =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat + 4 * (6 + w4.toNat)) ∧
    ((BitVec.setWidth 64 w5).toNat ≤ 0x04000000 →
      (((6#64 + BitVec.setWidth 64 w4) + BitVec.setWidth 64 w5) <<< (2 : Nat)) = apLenBv →
      w5.toNat ≤ 0x04000000 ∧ psLen = 6 + w4.toNat + w5.toNat) := by
  have hnt0Max : w4.toNat ≤ 0x04000000 := by rwa [bv32_setWidth64_toNat] at hnt0MaxB
  have h6lt : 4 * (6 + w4.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnt0Max 6)) (d_true rfl)
  have h5lt : 4 * (5 + w4.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnt0Max 5)) (d_true rfl)
  have hsh6 : ((6#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat = 4 * (6 + w4.toNat) := by
    have h := bv64_add_const_shl2 6 (BitVec.setWidth 64 w4)
      (by rw [bv32_setWidth64_toNat]; exact h6lt)
    rwa [bv32_setWidth64_toNat] at h
  have hnt0Fit : 6 + w4.toNat ≤ psLen :=
    Nat.le_of_mul_le_mul_left (hps4.symm ▸ hsh6 ▸ hnt0FitB) (d_true rfl)
  have hoff1Nat : ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)).toNat = 4 * (5 + w4.toNat) := by
    have h := bv64_add_const_shl2 5 (BitVec.setWidth 64 w4)
      (by rw [bv32_setWidth64_toNat]; exact h5lt)
    rwa [bv32_setWidth64_toNat] at h
  have hrpn1Ptr : (certPtr + BitVec.ofNat 64 auxOff + apOffBv) +
      ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) + 4#64 =
      certPtr + BitVec.ofNat 64 (auxOff + apOffBv.toNat + 4 * (6 + w4.toNat)) := by
    have hoff1Eq : ((5#64 + BitVec.setWidth 64 w4) <<< (2 : Nat)) =
        BitVec.ofNat 64 (4 * (5 + w4.toNat)) :=
      BitVec.eq_of_toNat_eq (by rw [hoff1Nat, bv64_ofNat_toNat_of_lt h5lt])
    rw [hapPtrEq, hoff1Eq, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ptr_add_ofNat_assoc, ptr_add_ofNat_assoc]
    congr 1; congr 1
    rw [← Nat.mul_succ,
      show (5 + w4.toNat).succ = 6 + w4.toNat by rw [Nat.succ_eq_add_one, Nat.add_right_comm]]
  refine ⟨hnt0Max, hnt0Fit, hoff1Nat, hrpn1Ptr, fun hnt1MaxB htotApB => ?_⟩
  have hnt1Max : w5.toNat ≤ 0x04000000 := by rwa [bv32_setWidth64_toNat] at hnt1MaxB
  have hadd1 : (6#64 + BitVec.setWidth 64 w4).toNat = 6 + w4.toNat := by
    rw [bv64_add_of_le (A := 6) (B := 0x04000000) (Nat.le_refl _) hnt0MaxB (by decide),
      bv32_setWidth64_toNat]; rfl
  have hadd2 : ((6#64 + BitVec.setWidth 64 w4) + BitVec.setWidth 64 w5).toNat =
      6 + w4.toNat + w5.toNat := by
    rw [bv64_add_of_le (A := 6 + 0x04000000) (B := 0x04000000)
      (by rw [hadd1]; exact Nat.add_le_add_left hnt0Max 6) hnt1MaxB (by decide), hadd1,
      bv32_setWidth64_toNat]
  have hsh := bv64_shl2_of_lt (x := (6#64 + BitVec.setWidth 64 w4) + BitVec.setWidth 64 w5)
    (by rw [hadd2]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4
          (Nat.add_le_add (Nat.add_le_add_left hnt0Max 6) hnt1Max)) (d_true rfl))
  have h1 := congrArg BitVec.toNat htotApB
  rw [hsh, hadd2, ← hps4] at h1
  exact ⟨hnt1Max, Nat.eq_of_mul_eq_mul_left (d_true rfl) h1.symm⟩

private c0_subexpr_slice! acSubSlice from cpc_check_sub_ac_body at []
  cut [kVmap at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         after_call "cpc_node_spack", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_loop]]
private c0_subexpr! acVmapRaw from cpc_check_sub_ac_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   after_call "cpc_node_spack", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_loop]
private c0_subexpr_slice! acVmapSlice from acVmapRaw at []
  cut [kBytes at [body 0, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF]]

public theorem cpc_check_sub_ac_wp (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hOpOk : Γ.Has "cpc_ac_op_sort_ok" cpcAcOpSortOkSpec)
    (hMatch : Γ.Has "cpc_ac_match_rpn" cpcAcMatchRpnSpec) :
    ∀ xs m Q X, cpcCheckSubAcSpec xs m Q X → Func.wp Γ cpc_check_sub_ac_body xs m Q X := by
  have hAcBytes := has_ac_check_bytes hAgree
  rintro ⟨workPtr, stepPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  rcases hu with ⟨hcf, hcertFit, htotN32, hnbEq, _, hauxFit, hauxEq, hstIn0, hstCert, hstWLen, _,
    hstScr, hstTotN, _, hstep4, hsh16, hstepEnd, hhdrMatch, _, _, _, _⟩
  have hctx := hact.1; have hworkFit := hact.2.1; have hwlLe := hact.2.2.1
  have hstEq := hact.2.2.2.1; have hconclLtH := hact.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv := rawDagCtx_inv hctx
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = d.nNodes := by
    dsimp [d, DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header (htotEq.symm ▸ htotN32)
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ch := certHdrAt cert; obtain ⟨_, hmSt0⟩ := cpcWork_focus_state hm
  have hmDag0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hcertLe64 : cert.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hsh16 hcertLe64 hmCert0
  rcases cpc_stepHdr_opc_props (sh := sh) hhdrMatch with
    ⟨hconclBv, hnPremBv, hnArgBv, hflZeroIff, _, _, hopcIff⟩
  have hconclLt : sh.concl.toNat < d.nNodes := by
    rw [hconclBv, UInt32.toNat_toBitVec, ← htotEq]; exact hconclLtH
  fsplit_wp acSubSlice_eq
  refine wp_let_tail1 fun kVmap hkVmap => ?_
  unfold acSubSlice
  refine wp_load_state_0 hmSt0 rfl ?_; fsteps_straight
  refine wp_ld_st64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; rw [hstIn0, hstCert]; c0_hcall hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; fsteps_straight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_; fsteps_straight
  refine wp_ld_sh0 hmSh hstepPtr ?_; fsteps_straight; refine wp_ld_sh0 hmSh hstepPtr ?_
  fsteps_straight
  refine wp_ld_sh_off 4 hmSh (congrArg (· + 4#64) hstepPtr) (by decide) sh.slice_concl ?_
  fsteps_straight
  refine wp_ld_sh_off 8 hmSh (congrArg (· + 8#64) hstepPtr) (by decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_ld_sh_off 12 hmSh (congrArg (· + 12#64) hstepPtr) (by decide) sh.slice_n_arg ?_
  fguard_ok herr0M => hopcB; fguard_ok herr0M => hfl0B; fguard_ok herr0M => hna4B
  have hopcAc : s.header.opc = StepOp.subAc.toUInt16 := (hopcIff StepOp.subAc.toUInt16).mp hopcB
  have hflags0 : s.header.flags = 0 := hflZeroIff.mp hfl0B
  have hsArg4 : s.header.nArg.toNat = 4 := by rw [← UInt32.toNat_toBitVec, ← hnArgBv, hna4B]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by
    rw [hnPremBv, UInt32.toNat_toBitVec]
  refine wp_call_node_addr_ctx hAddr hctx hmDag0 rfl rfl hconclLt rfl fun cnr _ hcnr hmCnr => ?_
  have hcnrS : d.nodeRec? s.header.concl.toNat = some cnr := by
    rwa [← UInt32.toNat_toBitVec, ← hconclBv]
  fsteps_straight; refine wp_ld_nr_opar hmCnr (congrArg (_ + ·) rfl) ?_
  fguard_ok herr0M => hcnrEqB
  rcases ac_concl_eq_props hctx hconclLt hcnr hcnrEqB with
    ⟨hcnrAr, hcnrOp, hlhsLt, hrhsLt, hlhsBv, hrhsBv⟩
  refine wp_ld_nr_a0 hmCnr rfl ?_; fsteps_straight
  refine wp_ld_nr_a1 hmCnr (congrArg (_ + ·) rfl) ?_
  refine wp_call_spack_ctx hSpack hctx hmDag0 rfl rfl hlhsLt
    (by dsimp only [Arg.val]; rw [hlhsBv, UInt32.toNat_toBitVec]) fun hspLhs => ?_
  rw [hlhsBv, hrhsBv]
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, mul4_div4_add hstep4]
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    rw [bv64_add_of_le (A := 4) (B := 2 ^ 32) (Nat.le_refl _)
      (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt sh.n_prem.isLt) (d_true rfl),
      bv32_setWidth64_toNat, hnPremEq]; rfl
  have haidxK : ∀ k < 4,
      (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
        4 + s.header.nPrem.toNat + k := fun k hk => by
    rw [bv64_add_of_le (A := 4 + 2 ^ 32) (B := 4)
      (haidxN ▸ Nat.add_le_add_left (Nat.le_of_lt s.header.nPrem.toBitVec.isLt) 4)
      (by rw [bv64_ofNat_toNat_of_lt (Nat.lt_trans hk (d_true rfl))]; exact Nat.le_of_lt hk)
      (d_true rfl), haidxN, bv64_ofNat_toNat_of_lt (Nat.lt_trans hk (d_true rfl))]
  have wpRdArg : ∀ {aIdx : Arg Val i64} {kOff : Nat} {cont : Tup Val [i32] → Expr Val Cont [i64]},
      kOff < 4 → aIdx.val.toNat = 4 + s.header.nPrem.toNat + kOff →
      wp Γ Q X (cont (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + kOff))), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := fun hk ha cont =>
    wp_call_rd_u32_off hRd32 hstepSub ha hcertFit (step_arg_rd_bnd (hsArg4.symm ▸ hk) hstepEnd)
      hmCert0 cont
  fsteps_straight
  refine wpRdArg (kOff := 0) (d_true rfl) (by dsimp only [Arg.val]; exact haidxN) ?_
  fsteps_straight; refine wpRdArg (kOff := 1) (d_true rfl) (haidxK 1 (d_true rfl)) ?_
  fsteps_straight; refine wpRdArg (kOff := 2) (d_true rfl) (haidxK 2 (d_true rfl)) ?_
  fsteps_straight; refine wpRdArg (kOff := 3) (d_true rfl) (haidxK 3 (d_true rfl)) ?_
  fsteps_straight
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 0)))) = apOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = apLenBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = mapOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = nVarsBv
  fguard_ok herr0M; fguard_ok herr0M => hapOLeB; fguard_ok herr0M => hapLLeB
  fguard_ok herr0M => hapLMod4B; fguard_ok herr0M => hapGe24B
  fguard_ok herr0M => hnvNzB; fguard_ok herr0M => hnvMaxB
  fguard_ok herr0M => hmapOLeB; fguard_ok herr0M => hmapLLeB
  rcases ac_step_arg_bounds (certPtr := certPtr) (auxOff := auxOff)
    hapOLeB hapLLeB hapLMod4B hapGe24B hnvNzB hnvMaxB hmapOLeB hmapLLeB
    with ⟨hapOLe, hapLLe, hapLMod4, hapGe24, hnvPos, hnvMax, hmapOLe, hmapLLe, hapPtrEq,
      hvmapPtrEq⟩
  rw [hauxEq] at hapOLe hapLLe hmapOLe hmapLLe
  have hapEndCert : auxOff + apOffBv.toNat + apLenBv.toNat ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸ Nat.le_trans
      (Nat.add_le_add_left (Nat.add_sub_of_le hapOLe ▸ Nat.add_le_add_left hapLLe _) auxOff) hauxFit
  have hvmapEndCert : auxOff + mapOffBv.toNat + 4 * (1 + nVarsBv.toNat) ≤ cert.length :=
    Nat.add_assoc auxOff _ _ ▸ Nat.le_trans
      (Nat.add_le_add_left (Nat.add_sub_of_le hmapOLe ▸ Nat.add_le_add_left hmapLLe _) auxOff)
      hauxFit
  let apBytes := (cert.drop (auxOff + apOffBv.toNat)).take apLenBv.toNat
  have h4div : 4 * (apLenBv.toNat / 4) = apLenBv.toNat :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hapLMod4)
  have hapBytesLen : apBytes.length = 4 * (apLenBv.toNat / 4) := by
    dsimp only [apBytes]
    rw [List.length_take_of_le
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hapEndCert)), h4div]
  obtain ⟨ps, hpsLen, hpsBo⟩ := Common.exists_words32 (apLenBv.toNat / 4) apBytes hapBytesLen
  have hps4 : 4 * ps.length = apLenBv.toNat := hpsLen ▸ h4div
  have hpsBnd : auxOff + apOffBv.toNat + 4 * ps.length ≤ cert.length := hps4.symm ▸ hapEndCert
  have hps6 : 6 ≤ ps.length :=
    Nat.le_of_mul_le_mul_left (show 4 * 6 ≤ 4 * ps.length from hps4.symm ▸ hapGe24) (d_true rfl)
  have wpApRd32 : ∀ {aOff : Arg Val i64} {idx : Nat} {cont : Tup Val [i64] → Expr Val Cont [i64]},
      (hidx : idx < ps.length) → aOff.val.toNat = 4 * idx →
      wp Γ Q X (cont (BitVec.setWidth 64 (ps[idx]'hidx), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
        (Arg.var (certPtr + BitVec.ofNat 64 auxOff + apOffBv), aOff, ()) cont) m :=
    fun hidx ha hk => wp_call_aux_rd32_off hAux32 hapPtrEq ha hcertFit
      (off_mul4_add4_le hpsBnd hidx) hmCert0
      (by rwa [auxRd32_slice_i32 hpsBnd (by rwa [hps4]) hidx])
  fsteps_straight
  refine wpApRd32 (idx := 0) (Nat.lt_of_lt_of_le (d_true rfl) hps6) rfl ?_; fguard_ok herr0M
  refine wpApRd32 (idx := 1) (Nat.lt_of_lt_of_le (d_true rfl) hps6) rfl ?_; fguard_ok herr0M => hm0B
  have hps1Zero : ps[1]'(Nat.lt_of_lt_of_le (d_true rfl) hps6) = 0#32 := by
    have h1 := congrArg BitVec.toNat hm0B
    rw [bv32_setWidth64_toNat] at h1; exact BitVec.eq_of_toNat_eq h1
  refine wpApRd32 (idx := 3) (Nat.lt_of_lt_of_le (d_true rfl) hps6) rfl ?_; fguard_ok herr0M
  refine wpApRd32 (idx := 2) (Nat.lt_of_lt_of_le (d_true rfl) hps6) rfl ?_
  fsteps_straight
  refine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 0) rfl hcertFit
    (Nat.mul_zero 4 ▸ off_mul4_add4_le (k := 0) hvmapEndCert
      (Nat.add_pos_left Nat.zero_lt_one _)) hmCert0 ?_
  fsteps_straight
  let acOpBv : BitVec 32 := BitVec.setWidth 32 (auxRd32 cert (auxOff + mapOffBv.toNat + 0))
  let acFlagsBv : BitVec 64 := BitVec.setWidth 64 (ps[2]'(Nat.lt_of_lt_of_le (d_true rfl) hps6))
  c0_hcall hOpOk
  intro rOp hrOp01 hrOpOk; fguard_ok herr0M => hrOpNz
  rcases hrOpOk (hrOp01.resolve_left hrOpNz) with ⟨hsortSpCases, hsortOkFn⟩
  have hacSortOk : acOpSortOkB (UInt32.ofBitVec acOpBv) (ps.getD 2 0#32).toNat
      (d.nodeSortExt cnr.a0.toNat) modeFlags = true := by
    have hgd2 : (ps.getD 2 0#32).toNat = acFlagsBv.toNat := by
      dsimp only [acFlagsBv]; rw [bv32_setWidth64_toNat, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (d_true rfl) hps6), Option.getD_some]
    rw [hgd2]; exact hsortOkFn _ (sortPackMatches_disj_of_acSp hsortSpCases hspLhs)
  rcases acOpSortOkB_op_bounds hacSortOk with ⟨hacOpLt16, hacOpNeDt⟩
  change acOpBv.toNat < 2 ^ 16 at hacOpLt16
  change acOpBv.toNat ≠ NodeOp.dtTester.toUInt16.toNat at hacOpNeDt
  fsteps_straight; rw [← hkVmap]; (try dsimp only)
  fsplit_wp acVmapSlice_eq
  refine wp_let_tail1 fun kBytes hkBytes => ?_
  unfold acVmapSlice
  refine cpc_validate_vmap_spack_zero
    (SortPred := fun σ => σ = d.nodeSortExt cnr.a0.toNat)
    hSpack hAux32 hctx hstTotN rfl hvmapPtrEq rfl rfl rfl rfl
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnvMax 1)) (d_true rfl))
    hvmapEndCert (fun _ _ hvtM => sortPackMatches_eq_of_acSp hsortSpCases hvtM hspLhs)
    hmDag0 hmSt0 herr0M fun _ hvmapOk => ?_
  refine wpApRd32 (idx := 4) (Nat.lt_of_lt_of_le (d_true rfl) hps6) rfl ?_
  let nToks0 := (ps[4]'(Nat.lt_of_lt_of_le (d_true rfl) hps6)).toNat
  fguard_ok herr0M => hnt0MaxB; fguard_ok herr0M => hnt0FitB
  have h5nt0Lt : 5 + nToks0 < ps.length :=
    Nat.lt_of_succ_le (by
      have h := (ac_rpn_tok_bounds (w5 := 0#32) hapPtrEq hps4 hnt0MaxB hnt0FitB).2.1
      rwa [Nat.succ_eq_add_one, Nat.add_right_comm])
  rcases ac_rpn_tok_bounds (w5 := ps[5 + nToks0]'h5nt0Lt)
    hapPtrEq hps4 hnt0MaxB hnt0FitB with ⟨_, h6nt0Le, hoff1Nat, hrpn1Ptr, hnt1K⟩
  fsteps_straight; refine wpApRd32 (idx := 5 + nToks0) h5nt0Lt hoff1Nat ?_
  let nToks1 := (ps[5 + nToks0]'h5nt0Lt).toNat
  fguard_ok herr0M => hnt1MaxB; fguard_ok herr0M => htotApB
  rcases hnt1K hnt1MaxB htotApB with ⟨_, hpsExact⟩
  rcases pack_nv_op_props (nVars := nVarsBv) (acOp := acOpBv)
    (Nat.lt_of_le_of_lt hnvMax (d_true rfl)) with ⟨hnvOpLo, hnvOpHi⟩
  have hpkEq : nVarsBv ||| (BitVec.setWidth 64 acOpBv <<< (OfNat.ofNat 32 : Nat)) =
      nVarsBv ||| (BitVec.setWidth 64 acOpBv <<< 32) := rfl
  have h5nt0Le : 5 + nToks0 ≤ ps.length := Nat.le_of_lt h5nt0Lt
  rcases bytesOf32_subslice hpsBnd (by rwa [hps4]) 5 nToks0 h5nt0Le with ⟨ht0Len, ht0Bo⟩
  rcases bytesOf32_subslice hpsBnd (by rwa [hps4]) (6 + nToks0) nToks1
    (Nat.le_of_eq hpsExact.symm) with ⟨ht1Len, ht1Bo⟩
  have ht0Bnd : auxOff + apOffBv.toNat + 20 + 4 * nToks0 ≤ cert.length := by
    rw [Nat.add_assoc, show 20 + 4 * nToks0 = 4 * (5 + nToks0) by rw [Nat.mul_add]]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h5nt0Le) _) hpsBnd
  have ht1Bnd : auxOff + apOffBv.toNat + 4 * (6 + nToks0) + 4 * nToks1 ≤ cert.length := by
    rw [Nat.add_assoc, ← Nat.mul_add, ← hpsExact]; exact hpsBnd
  fsteps_straight; c0_hcall hMatch
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, auxOff + apOffBv.toNat + 20, auxOff + mapOffBv.toNat,
    (ps.drop 5).take nToks0, F, hctx, hworkFit, hwlLe, hstEq,
    by rw [hpkEq, hnvOpLo]; exact hnvPos, by rw [hpkEq, hnvOpLo]; exact hnvMax,
    by rw [hpkEq, hnvOpHi]; exact hacOpLt16, by rw [hpkEq, hnvOpHi]; exact hacOpNeDt, hlhsLt,
    by change _ + BitVec.ofNat 64 20 = _; rw [hapPtrEq, ptr_add_ofNat_assoc],
    by rw [bv32_setWidth64_toNat]; exact ht0Len,
    by rw [ht0Len]; exact ht0Bnd, by simpa only [ht0Len] using ht0Bo,
    hvmapPtrEq, by rw [hpkEq, hnvOpLo]; exact hvmapEndCert, hm, fun rM0 m0 hrM0_01 hm0 hrM0Ok => ?_⟩
  fguard_ok (herr0 m0 hm0) => hrM0Nz
  have hmatch0 : AcRpnMatchesDag d (UInt16.ofNat acOpBv.toNat)
      (auxVmapTids (cert.drop (auxOff + mapOffBv.toNat)) 0 nVarsBv.toNat)
      ((ps.drop 5).take nToks0) cnr.a0.toNat := by
    have h0 := hrM0Ok (hrM0_01.resolve_left hrM0Nz); dsimp only at h0
    rw [hpkEq, hnvOpLo, hnvOpHi] at h0; exact h0
  fsteps_straight; c0_hcall hMatch
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws, auxOff + apOffBv.toNat + 4 * (6 + nToks0),
    auxOff + mapOffBv.toNat, (ps.drop (6 + nToks0)).take nToks1, F,
    hctx, hworkFit, hwlLe, hstEq,
    by rw [hpkEq, hnvOpLo]; exact hnvPos, by rw [hpkEq, hnvOpLo]; exact hnvMax,
    by rw [hpkEq, hnvOpHi]; exact hacOpLt16, by rw [hpkEq, hnvOpHi]; exact hacOpNeDt, hrhsLt,
    hrpn1Ptr, by rw [bv32_setWidth64_toNat]; exact ht1Len,
    by rw [ht1Len]; exact ht1Bnd, by simpa only [ht1Len] using ht1Bo,
    hvmapPtrEq, by rw [hpkEq, hnvOpLo]; exact hvmapEndCert, hm0,
    fun rM1 m1 hrM1_01 hm1 hrM1Ok => ?_⟩
  fguard_ok (herr0 m1 hm1) => hrM1Nz
  have hmatch1 : AcRpnMatchesDag d (UInt16.ofNat acOpBv.toNat)
      (auxVmapTids (cert.drop (auxOff + mapOffBv.toNat)) 0 nVarsBv.toNat)
      ((ps.drop (6 + nToks0)).take nToks1) cnr.a1.toNat := by
    have h1 := hrM1Ok (hrM1_01.resolve_left hrM1Nz); dsimp only at h1
    rw [hpkEq, hnvOpLo, hnvOpHi] at h1; exact h1
  rw [← hkBytes]; (try dsimp only)
  obtain ⟨_, hmSt1⟩ := cpcWork_focus_state hm1
  fsteps_straight
  refine wp_load_state_u64 40 hmSt1 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  fsteps_straight
  refine wp_load_state_u64 72 hmSt1 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  fsteps_straight; rw [hstWLen, hstScr]
  have hrawSw := ac_rawSw_nat hscrOffLe
  have hrawMod8 : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (4 : Nat)) <<< (4 : Nat)).toNat %
      8 = 0 := by
    rw [hrawSw, show (remScr / 16) * 16 = ((remScr / 16) * 2) * 8 by rw [Nat.mul_assoc]]
    exact Nat.mul_mod_left _ 8
  refine wp_sub_clamp_work_len rfl rfl (hrawSw ▸ Nat.div_mul_le_self remScr 16) hrawMod8 rfl
    fun swBv hsw => ?_
  have hswLe := hsw.1; have hsw30 := hsw.2.1
  fsteps_straight
  refine wp_load_state_u64 72 hmSt1 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hstScr]
  have haux0End : auxOff + 0 + 0 ≤ cert.length := Nat.le_trans (Nat.le_add_right auxOff _) hauxFit
  obtain ⟨hapBLen, _, wb, Rsub, hwbL, hmSub, hrestSub⟩ := cpc_sub_aux_two_spans_ok
    (o2 := 0) (l2 := 0) hapPtrEq rfl hapEndCert haux0End (Or.inl rfl) hcertFit
    (scrBase_fit hworkFit hscrOffLe) hswLe hm1
  have hmAc : (bytes (certPtr + BitVec.ofNat 64 auxOff + apOffBv) apBytes ⋆ bytes 0#64 [] ⋆
      bytes (workPtr + BitVec.ofNat 64 wl.scratchOff) wb ⋆ Rsub) m1 := by
    simp only [sliceBytes, List.take_zero, bytes_nil] at hmSub ⊢; exact hmSub
  fsteps_straight; c0_hcall hAcBytes
  refine ⟨apBytes, [], wb, Rsub, hmAc, hapBLen.symm, rfl, hwbL.symm,
    by change (sliceBytes cert (auxOff + apOffBv.toNat) apLenBv.toNat).length < 2 ^ 60
       rw [hapBLen]
       exact Nat.lt_trans (Nat.lt_of_le_of_lt
         (Nat.le_trans hapLLe (Nat.sub_le _ _)) c.header.auxBytes.toBitVec.isLt) (d_true rfl),
    by decide, Nat.lt_of_le_of_lt (hwbL ▸ hsw30) (d_true rfl),
    fun ar wb' mF hwb'L _hr01 hmF hacOk => ?_⟩
  have hmFinal : InvMem mF := hrestSub wb' mF (hwb'L.trans hwbL)
    (by simp only [sliceBytes, List.take_zero, bytes_nil] at hmF ⊢; exact hmF)
  fguard_split har1 =>
    refine hQ 1#64 mF (Or.inr rfl) hmFinal fun _ => ?_
    obtain ⟨ps', hps'Bo, hvalid⟩ := hacOk har1
    rw [bytesOf32_inj (hps'Bo.trans hpsBo.symm)] at hvalid
    have hm0Valid : AC.AcMode0Valid ps := hvalid.elim id fun h1 => by
      have hget1 := h1.2.2.2.1
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (d_true rfl) hps6),
        Option.getD_some, hps1Zero] at hget1
      cases hget1
    have hgd4 : (ps.getD 4 0#32).toNat = nToks0 := by
      dsimp only [nToks0]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (d_true rfl) hps6), Option.getD_some]
    have hgd5 : (ps.getD (5 + nToks0) 0#32).toNat = nToks1 := by
      dsimp only [nToks1]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h5nt0Lt, Option.getD_some]
    exact ⟨hopcAc, hflags0, cnr, UInt32.ofBitVec acOpBv, ps,
      auxVmapTids (cert.drop (auxOff + mapOffBv.toNat)) 0 nVarsBv.toNat,
      hcnrS, hcnrAr, hcnrOp,
      by simp only [auxVmapTids, List.length_map, List.length_range]; exact hnvPos,
      hacSortOk, hvmapOk, hm0Valid, by rw [hgd4, hgd5]; exact hpsExact,
      by rw [hgd4]; simpa [UInt32.toNat_ofBitVec] using hmatch0,
      by rw [hgd4, hgd5]; simpa [UInt32.toNat_ofBitVec] using hmatch1⟩
  fsteps_straight; exact herr0 mF hmFinal

#assert_std3 cpc_check_sub_ac_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
