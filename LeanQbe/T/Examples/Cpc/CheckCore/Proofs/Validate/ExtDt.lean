/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Framing
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Algebraic Datatype (`PROB.DT`) Validator WP Proofs & `DtDeclsWf` Bridge (`Validate.ExtDt`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for:
- `cpc_dt_check_ctor`
- `cpc_dt_ctor_inhab`
- `cpc_validate_dt`

And proves the pure soundness bridge `dtDeclsWfWithTablesB_of_rawDtTableOk` connecting
`RawDtTableOk in0` to SMT-LIB 2.6 §4.2.3 constructive inhabitation (`Wire.dtDeclsWfWithTablesB`,
closing `S4-04`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Compact `PROB.DT` Framing & Arithmetic Helpers -/

private theorem prob_sym_rec_fit {in0 : List UInt8} (hpf : RawProbFramed in0) {symId : Nat}
    (hsym : symId < (probHdrAt in0).toWire.nSyms.toNat) :
    64 + 16 * ((probHdrAt in0).n_sorts.toNat + symId) + 16 ≤ in0.length := by
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  have hns : (probHdrAt in0).n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := rfl
  have h1 := hpb.2.2.1; have h2 := hpb.2.2.2.1; have h3 := hpb.2.2.2.2.2.1
  have h4 := hpb.2.2.2.2.2.2.2.1; have h5 := hpb.2.2.2.2.2.2.2.2.2.1
  have h6 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1; have h7 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h8 := Wire.align8_ge ((probHdrAt in0).toWire.layout.assertOff +
    4 * (probHdrAt in0).toWire.nAsserts.toNat)
  have h9 := hpb.2.2.2.2.2.2.2.2.2.2.1
  omega

private theorem prob_pool_len_fit {in0 : List UInt8} (hpf : RawProbFramed in0) :
    4 * ((probHdrAt in0).toWire.layout.poolOff / 4 + (probHdrAt in0).toWire.nPool.toNat) ≤
      in0.length := by
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  have h1 := hpb.2.2.2.2.1; have h2 := hpb.2.2.2.2.2.1
  have h3 := hpb.2.2.2.2.2.2.2.1; have h4 := hpb.2.2.2.2.2.2.2.2.2.1
  have h5 := hpb.2.2.2.2.2.2.2.2.2.2.1; have h6 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h7 := hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h8 := Wire.align8_ge ((probHdrAt in0).toWire.layout.assertOff +
    4 * (probHdrAt in0).toWire.nAsserts.toNat)
  omega

private theorem rawLocalPoolBase_prob_eq (in0Ptr : BitVec 64) {in0 : List UInt8}
    (hpf : RawProbFramed in0) :
    rawLocalPoolBase false in0Ptr in0Ptr in0 [] =
      in0Ptr + BitVec.ofNat 64 (4 * ((probHdrAt in0).toWire.layout.poolOff / 4)) := by
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  unfold rawLocalPoolBase; simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1; congr 1; omega

private theorem dt_word_eq_u32 {in0 : List UInt8} {dtWordOff nDt pos : Nat} {u : UInt32}
    (hpos : pos < nDt)
    (hw : (rawDtWords in0 dtWordOff nDt)[pos]'(by rw [rawDtWords_size]; exact hpos) = u) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos))).toNat = u.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
    ← rawDtWords_get in0 dtWordOff nDt pos hpos, hw]

private theorem dt_nctors_eq {in0 : List UInt8} {dtWordOff : Nat} {nDt : BitVec 32}
    {pos : BitVec 64} {dw : DtDeclWire} {mid : Nat}
    (hpos2 : pos.toNat + 2 ≤ nDt.toNat)
    (hw1 : (rawDtWords in0 dtWordOff nDt.toNat)[pos.toNat + 1]'(by
      rw [rawDtWords_size]; omega) = UInt32.ofNat dw.ctors.size)
    (hctAt : DtCtorsAt (rawDtWords in0 dtWordOff nDt.toNat) (pos.toNat + 2) dw.ctors.toList mid) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))).toNat =
      dw.ctors.size := by
  have hlt32 := nDt.isLt
  have hp1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
  have hsz32 : dw.ctors.size < 2 ^ 32 := by
    have h1 := dtCtorsAt_len_le hctAt; have h2 := dtCtorsAt_pos_le hctAt
    rw [rawDtWords_size] at h2; simp at h1; omega
  rw [hp1, dt_word_eq_u32 (by omega) hw1]; exact UInt32.toNat_ofNat_of_lt hsz32

private theorem dt_nsels_eq {in0 : List UInt8} {dtWordOff : Nat} {nDt : BitVec 32}
    {pCur : BitVec 64} {cw : DtCtorWire}
    (hfit : pCur.toNat + 2 + cw.selSyms.size ≤ nDt.toNat)
    (hw1 : (rawDtWords in0 dtWordOff nDt.toNat)[pCur.toNat + 1]'(by
      rw [rawDtWords_size]; omega) = UInt32.ofNat cw.selSyms.size) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))).toNat =
      cw.selSyms.size := by
  have hlt32 := nDt.isLt
  have hp1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := bv64_add1_val_toNat (by omega)
  have hsz32 : cw.selSyms.size < 2 ^ 32 := by omega
  rw [hp1, dt_word_eq_u32 (by omega) hw1]; exact UInt32.toNat_ofNat_of_lt hsz32

private theorem dt_drop_lt_of_pos_lt {ws : Array UInt32} {dts : Array DtDeclWire}
    {pos dIdx nDt : Nat} (hpos : pos < nDt) (hrem : DtDeclsAt ws pos (dts.toList.drop dIdx) nDt) :
    dIdx < dts.size := by
  by_cases hlt : dIdx < dts.size
  · exact hlt
  · have hnil : dts.toList.drop dIdx = [] := by rw [List.drop_eq_nil_iff]; simp; omega
    rw [hnil] at hrem; have := hrem.1; omega

private theorem dt_drop_eq_of_pos_eq {ws : Array UInt32} {dts : Array DtDeclWire}
    {dIdx nDt : Nat} (hdLe : dIdx ≤ dts.size) (hws : ws.size = nDt)
    (hrem : DtDeclsAt ws nDt (dts.toList.drop dIdx) nDt) : dIdx = dts.size := by
  by_cases heq : dIdx = dts.size
  · exact heq
  · have hdLt : dIdx < dts.size := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hdLt)] at hrem
    have := hrem.1; omega

private theorem dt_pcur_next {nDt : BitVec 32} {pCur : BitVec 64} {nSelsW : BitVec 32} {k : Nat}
    (hfit : pCur.toNat + 2 + k ≤ nDt.toNat) (hns : nSelsW.toNat = k) :
    (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat = pCur.toNat + 2 + k := by
  have hlt32 := nDt.isLt
  have hp2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 := bv64_add2_val_toNat (by omega)
  rw [bv64_add_toNat (by rw [hp2, bv32_setWidth64_toNat]; omega), hp2, bv32_setWidth64_toNat, hns]

/-! ## 2. `cpc_dt_check_ctor` & `cpc_dt_ctor_inhab` WP Proofs -/

public theorem cpc_dt_check_ctor_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hSymUses : Γ.Has "cpc_dt_sym_uses" cpcDtSymUsesSpec) :
    ∀ xs m Q X, cpcDtCheckCtorSpec xs m Q X →
      Func.wp Γ cpc_dt_check_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, dtId, cpos, ⟨⟩⟩ m Q X
    ⟨mode, in0, nDecls, cw, R, hpfm, hfit, hsymOk, hdtBase, hnDtEq, hdtFr, hcposFit,
      hctorW, hnselW, hselWs, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hpb := probLayout_bounds hpfm.1; dsimp only at hpb
  have hdtBnd := probLayout_dt_bounds hpfm.1; dsimp only at hdtBnd
  let ph := probHdrAt in0
  let dtWordOff := ph.toWire.layout.dtOff / 4
  have hdtBase4 : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) := by
    rw [hdtBase]; dsimp only [ph, dtWordOff]; congr 1; congr 1; omega
  have hdtLen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length := by
    dsimp only [ph, dtWordOff]; omega
  have hmPh := bytes_focus_probHdr hpfm.1.1 (by omega) hm
  have hpoolBaseEq := rawLocalPoolBase_prob_eq in0Ptr hpfm.1
  have hpoolLen := prob_pool_len_fit hpfm.1
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_dt_check_ctor_body
  (try c0_hstraight)
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, fun h => absurd rfl h,
    by simpa [cpcBufs] using hhm.elim, ?_⟩
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by omega, hhm.elim, ?_⟩
  have hcposAdd1 : (cpos + (1 : Val i64)).toNat = cpos.toNat + 1 := by
    have := nDt.isLt; exact bv64_add1_val_toNat (by omega)
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hcposAdd1]; omega, hhm.elim, ?_⟩
  (try c0_hstraight)
  refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_syms ph) ?_
  c0_hstraight
  let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + cpos.toNat))
  let nSelsW : BitVec 32 :=
    BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (cpos + (1 : Val i64)).toNat))
  have hctorNat : ctorW.toNat = cw.ctorSym.toNat := by
    dsimp only [ctorW]; rw [hctorW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cw.ctorSym.toNat_lt]
  have hnsNat : nSelsW.toNat = cw.selSyms.size := by
    have hsz32 : cw.selSyms.size < 2 ^ 32 := by have := nDt.isLt; omega
    dsimp only [nSelsW, dtWordOff, ph]
    rw [hcposAdd1, ← Nat.add_assoc, hnselW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz32]
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcsLtB => ?_)
  have hcsLt : cw.ctorSym.toNat < ph.toWire.nSyms.toNat := by
    have h1 := bv32_ule_false (by dsimp [Arg.val] at hcsLtB; exact hcsLtB)
    change ctorW.toNat < ph.n_syms.toNat at h1; rwa [hctorNat] at h1
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymUses
  refine ⟨in0Ptr, in0, dtWordOff, nDecls, R, hdtBase4, hfit, hdtLen, hdtFr, hhm.elim, ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun huse1B => ?_)
  have huseCtor : rawDtSymUses in0 dtWordOff nDt.toNat cw.ctorSym.toNat = 1 := by
    have heq : BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat ctorW.toNat) = 1#64 :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at huse1B; exact huse1B)
    have hle : rawDtSymUses in0 dtWordOff nDt.toNat ctorW.toNat < 2 ^ 64 := by
      have h1 := rawDtSymUses_le_nDt (wantSym := ctorW.toNat) hdtFr
      have h2 := nDt.isLt; dsimp only [dtWordOff, ph]; omega
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle, hctorNat] at hnat; exact hnat
  have hcyrOk := hsymOk cw.ctorSym.toNat hcsLt
  have hsymOffEq : ph.toWire.layout.symOff = 64 + 16 * ph.n_sorts.toNat := hpb.2.1
  have hcyrFit := prob_sym_rec_fit hpfm.1 hcsLt
  let cyr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat))
  have hmCyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat))
    hcyrFit (by omega) hhm.elim
  have hcyrRecEq : symRecAt in0 (ph.toWire.layout.symOff + 16 * cw.ctorSym.toNat) = cyr := by
    dsimp only [cyr]; rw [hsymOffEq]; congr 1; omega
  have hcyrAddr :
      in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)) +
        (BitVec.setWidth 64 ctorW <<< (4 : Nat)) =
      in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat)) := by
    rw [bv32_idx_shl4_eq, bv32_idx_shl4_eq, hctorNat, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc]
    congr 1; congr 1; omega
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmCyr
    (by dsimp [Arg.val]; exact congrArg (· + 4#64) hcyrAddr)
    (by rw [cyr.toBytes_length]; decide) (by rw [cyr.toBytes_length]; decide) cyr.slice_kind_arity
      ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hckindB => ?_)
  have hckind : (cyr.kind_arity &&& 0xFF#32) = 2#32 :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hckindB; exact hckindB)
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmCyr
    (by dsimp [Arg.val]; exact congrArg (· + 4#64) hcyrAddr)
    (by rw [cyr.toBytes_length]; decide) (by rw [cyr.toBytes_length]; decide) cyr.slice_kind_arity
      ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcarB => ?_)
  have hcar : (cyr.kind_arity >>> 8).toNat = cw.selSyms.size := by
    have heq : (cyr.kind_arity >>> 8) = nSelsW :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcarB; exact hcarB)
    rw [heq, hnsNat]
  (try c0_hstraight)
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) hmCyr
    (by dsimp [Arg.val]; exact congrArg (· + 8#64) hcyrAddr)
    (by rw [cyr.toBytes_length]; decide) (by rw [cyr.toBytes_length]; decide) cyr.slice_ret_sort ?_
  (try c0_hstraight)
  have hcyrRetLt : cyr.ret_sort.toNat < ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.1; rwa [hcyrRecEq] at h1
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
  refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
    by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hcyrRetLt,
    by simpa [cpcBufs] using hhm.elim, ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hretSpB => ?_)
  have hdtSpEq : rawSortPack in0 in0 ph.toWire.nSorts.toNat cyr.ret_sort.toNat =
      (9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat := by
    have heq : rawSortPack in0 [] ph.toWire.nSorts.toNat cyr.ret_sort.toNat =
        ((9#64 <<< (32 : Nat)) ||| BitVec.setWidth 64 dtId) :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hretSpB; exact hretSpB)
    have hsw : BitVec.setWidth 64 dtId = BitVec.ofNat 64 dtId.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (by have := dtId.isLt; omega)]
    rw [← hsw, ← heq, rawDtSortPack_in0 in0 [] hcyrRetLt]
  have hcyrArgBnd : cyr.arg_pool_off.toNat + cw.selSyms.size ≤ ph.toWire.nPool.toNat := by
    have h1 := hcyrOk.2.2.2.1; rw [hcyrRecEq, hcar] at h1; exact h1
  have hcyrPoolLt : RawPoolLt in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat)
      cw.selSyms.size ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.2.2; rw [hcyrRecEq, hcar] at h1; exact h1
  c0_hstraight
  refine wp_loop_inv (ts := [i32])
    (fun (j, ()) mL =>
      mL = m ∧ j.toNat ≤ cw.selSyms.size ∧
      ∀ k (hk : k < cw.selSyms.size), k < j.toNat →
        let selSym := (cw.selSyms[k]'hk).toNat
        selSym < ph.toWire.nSyms.toNat ∧
        rawDtSymUses in0 dtWordOff nDt.toNat selSym = 1 ∧
        let syr := symRecAt in0 (64 + 16 * (ph.toWire.nSorts.toNat + selSym))
        (syr.kind_arity &&& 0xFF#32) = 3#32 ∧
        (syr.kind_arity >>> 8).toNat = 1 ∧
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat)) =
          ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) ∧
        RawSortMatchExact in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + k)))
    (fun (j, ()) _ => cw.selSyms.size - j.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J (j, ()) mL ⟨hmEq, hjLe, hpre⟩ ih => ?_)
  subst hmEq; c0_hstraight
  refine wp_jnz_split' (fun hjltB => ?_) (fun hjgeB => ?_)
  · have hjLt : j.toNat < cw.selSyms.size := by
      have h1 := bv32_ult_true (by dsimp [Arg.val] at hjltB; exact hjltB)
      change j.toNat < nSelsW.toNat at h1; omega
    have hcposAdd2 : (cpos + (2 : Val i64)).toNat = cpos.toNat + 2 := by
      have := nDt.isLt; exact bv64_add2_val_toNat (by omega)
    have hidxSel : (cpos + (2 : Val i64) + BitVec.setWidth 64 j).toNat =
        cpos.toNat + 2 + j.toNat := by
      have := nDt.isLt
      rw [bv64_add_toNat (by rw [hcposAdd2, bv32_setWidth64_toNat]; omega),
        hcposAdd2, bv32_setWidth64_toNat]
    (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hidxSel]; omega, hhm.elim, ?_⟩
    (try c0_hstraight)
    refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_syms ph) ?_
    c0_hstraight
    let selW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0
      (dtWordOff + (cpos + (2 : Val i64) + BitVec.setWidth 64 j).toNat))
    have hselNat : selW.toNat = (cw.selSyms[j.toNat]'hjLt).toNat := by
      dsimp only [selW, dtWordOff, ph]
      rw [hidxSel, ← Nat.add_assoc, ← Nat.add_assoc, hselWs j.toNat hjLt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (cw.selSyms[j.toNat]'hjLt).toNat_lt]
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hssLtB => ?_)
    have hssLt : (cw.selSyms[j.toNat]'hjLt).toNat < ph.toWire.nSyms.toNat := by
      have h1 := bv32_ule_false (by dsimp [Arg.val] at hssLtB; exact hssLtB)
      change selW.toNat < ph.n_syms.toNat at h1; rwa [hselNat] at h1
    (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymUses
    refine ⟨in0Ptr, in0, dtWordOff, nDecls, R, hdtBase4, hfit, hdtLen, hdtFr, hhm.elim, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun huseSelB => ?_)
    have huseSel : rawDtSymUses in0 dtWordOff nDt.toNat (cw.selSyms[j.toNat]'hjLt).toNat = 1 := by
      have heq : BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat selW.toNat) = 1#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at huseSelB; exact huseSelB)
      have hle : rawDtSymUses in0 dtWordOff nDt.toNat selW.toNat < 2 ^ 64 := by
        have h1 := rawDtSymUses_le_nDt (wantSym := selW.toNat) hdtFr
        have h2 := nDt.isLt; dsimp only [dtWordOff, ph]; omega
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle, hselNat] at hnat; exact hnat
    let selSym := (cw.selSyms[j.toNat]'hjLt).toNat
    have hsyrOk := hsymOk selSym hssLt
    have hsyrFit := prob_sym_rec_fit hpfm.1 hssLt
    let syr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + selSym))
    have hmSyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + selSym))
      hsyrFit (by omega) hhm.elim
    have hsyrRecEq : symRecAt in0 (ph.toWire.layout.symOff + 16 * selSym) = syr := by
      dsimp only [syr]; rw [hsymOffEq]; congr 1; omega
    have hsyrAddr :
        in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)) +
          (BitVec.setWidth 64 selW <<< (4 : Nat)) =
        in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + selSym)) := by
      rw [bv32_idx_shl4_eq, bv32_idx_shl4_eq, hselNat, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc]
      congr 1; congr 1; omega
    (try c0_hstraight)
    refine wp_load_bytes_off 4 rfl (by decide) hmSyr
      (by dsimp [Arg.val]; exact congrArg (· + 4#64) hsyrAddr)
      (by rw [syr.toBytes_length]; decide) (by rw [syr.toBytes_length]; decide)
        syr.slice_kind_arity ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hskindB => ?_)
    have hskind : (syr.kind_arity &&& 0xFF#32) = 3#32 :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hskindB; exact hskindB)
    (try c0_hstraight)
    refine wp_load_bytes_off 4 rfl (by decide) hmSyr
      (by dsimp [Arg.val]; exact congrArg (· + 4#64) hsyrAddr)
      (by rw [syr.toBytes_length]; decide) (by rw [syr.toBytes_length]; decide)
        syr.slice_kind_arity ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsarB => ?_)
    have hsar : (syr.kind_arity >>> 8).toNat = 1 := by
      have heq : (syr.kind_arity >>> 8) = 1#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hsarB; exact hsarB)
      rw [heq]; rfl
    have hsyrArgBnd : syr.arg_pool_off.toNat + 1 ≤ ph.toWire.nPool.toNat := by
      have h1 := hsyrOk.2.2.2.1; rw [hsyrRecEq, hsar] at h1; exact h1
    have hsyrArgSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat) <
          ph.toWire.nSorts.toNat := by
      have h1 := hsyrOk.2.2.2.2; rw [hsyrRecEq, hsar] at h1; simpa using h1 0 (by decide)
    have hsyrRetLt : syr.ret_sort.toNat < ph.toWire.nSorts.toNat := by
      have h1 := hsyrOk.2.2.1; rwa [hsyrRecEq] at h1
    (try c0_hstraight)
    refine wp_load_bytes_off 12 rfl (by decide) hmSyr
      (by dsimp [Arg.val]; exact congrArg (· + 12#64) hsyrAddr)
      (by rw [syr.toBytes_length]; decide) (by rw [syr.toBytes_length]; decide)
        syr.slice_arg_pool_off ?_
    (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, ph.toWire.layout.poolOff / 4, R, hpoolBaseEq, hfit,
      by rw [bv32_setWidth64_toNat]; dsimp only [ph] at hsyrArgBnd ⊢; omega, hhm.elim, ?_⟩
    (try c0_hstraight)
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    (try c0_hstraight)
    have hselArgW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 syr.arg_pool_off).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat) := by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true,
        ↓reduceIte]; rw [hselArgW]; exact hsyrArgSidLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hselArgSpB => ?_)
    have hselArgSp :
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat)) =
        ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) := by
      have heq : rawSortPack in0 [] ph.toWire.nSorts.toNat
            (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
              (BitVec.setWidth 64 syr.arg_pool_off).toNat))).toNat =
          ((9#64 <<< (32 : Nat)) ||| BitVec.setWidth 64 dtId) :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hselArgSpB; exact hselArgSpB)
      rw [hselArgW] at heq
      have hsw : BitVec.setWidth 64 dtId = BitVec.ofNat 64 dtId.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (by have := dtId.isLt; omega)]
      rw [← hsw, ← heq, rawDtSortPack_in0 in0 [] hsyrArgSidLt]
    (try c0_hstraight)
    refine wp_load_bytes_off 12 rfl (by decide) hmCyr
      (by dsimp [Arg.val]; exact congrArg (· + 12#64) hcyrAddr)
      (by rw [cyr.toBytes_length]; decide) (by rw [cyr.toBytes_length]; decide)
        cyr.slice_arg_pool_off ?_
    (try c0_hstraight)
    have hcaIdx : (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat =
        cyr.arg_pool_off.toNat + j.toNat := by
      have := cyr.arg_pool_off.isLt; have := j.isLt
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
        bv32_setWidth64_toNat, bv32_setWidth64_toNat]
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, ph.toWire.layout.poolOff / 4, R, hpoolBaseEq, hfit,
      by rw [hcaIdx]; dsimp only [ph] at hcyrArgBnd ⊢; omega, hhm.elim, ?_⟩
    (try c0_hstraight)
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    (try c0_hstraight)
    refine wp_load_bytes_off 8 rfl (by decide) hmSyr
      (by dsimp [Arg.val]; exact congrArg (· + 8#64) hsyrAddr)
      (by rw [syr.toBytes_length]; decide) (by rw [syr.toBytes_length]; decide) syr.slice_ret_sort
        ?_
    (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hsyrRetLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    (try c0_hstraight)
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    (try c0_hstraight)
    have hctorArgW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
      rw [hcaIdx, ← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hctorArgSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) <
          ph.toWire.nSorts.toNat := hcyrPoolLt j.toNat hjLt
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true,
        ↓reduceIte]; rw [hctorArgW]; exact hctorArgSidLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hretEqB => ?_)
    have hselRetSp :
        rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat =
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat)) := by
      have heq : rawSortPack in0 [] ph.toWire.nSorts.toNat syr.ret_sort.toNat =
          rawSortPack in0 [] ph.toWire.nSorts.toNat
            (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
              (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hretEqB; exact hretEqB)
      rw [hctorArgW] at heq
      rw [rawDtSortPack_in0 in0 [] hsyrRetLt, rawDtSortPack_in0 in0 [] hctorArgSidLt] at heq
      exact heq
    c0_hstraight
    refine wp_join0_same
      ((rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) = 4#64 →
        syr.ret_sort.toNat =
          u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat))
      (fun _ harrEq => by
        have hjSucc : (j + 1#32).toNat = j.toNat + 1 := by
          have := nSelsW.isLt
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        c0_hfast_nogrp_nobound
        refine ih (j + 1#32, ()) mL (by dsimp only; rw [hjSucc]; omega)
          ⟨rfl, by rw [hjSucc]; omega, fun k hk hkj' => ?_⟩
        rw [hjSucc] at hkj'
        by_cases hkj : k < j.toNat
        · exact hpre k hk hkj
        · have heq : k = j.toNat := by omega
          subst heq; exact ⟨hssLt, huseSel, hskind, hsar, hselArgSp, ⟨hselRetSp, harrEq⟩⟩)
      (fun _ hJArr => by
        refine wp_jnz_split' (fun _ => ?_) (fun hne4B => by
          have hne4 :
              (rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) ≠ 4#64 := by
            have h1 : (rawSortPack in0 [] ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) ≠
                4#64 := of_decide_eq_false
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hne4B; exact hne4B)
            rwa [rawDtSortPack_in0 in0 [] hsyrRetLt] at h1
          c0_hfast_nogrp_nobound; exact hJArr (fun h4 => absurd h4 hne4))
        (try c0_hstraight)
        refine wp_load_bytes_off 8 rfl (by decide) hmSyr
          (by dsimp [Arg.val]; exact congrArg (· + 8#64) hsyrAddr)
          (by rw [syr.toBytes_length]; decide) (by rw [syr.toBytes_length]; decide)
          syr.slice_ret_sort ?_
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsidEqB => by
          have hsidEq : syr.ret_sort.toNat =
              u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
            have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hsidEqB; exact hsidEqB)
            exact (congrArg BitVec.toNat heq).trans hctorArgW
          c0_hfast_nogrp_nobound; exact hJArr (fun _ => hsidEq)))
  · have hjGe : cw.selSyms.size ≤ j.toNat := by
      have h1 := bv32_ult_false (by dsimp [Arg.val] at hjgeB; exact hjgeB)
      change nSelsW.toNat ≤ j.toNat at h1; omega
    have hjEq : j.toNat = cw.selSyms.size := by omega
    c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr rfl) (fun _ =>
      ⟨hcsLt, huseCtor, hckind, hcar, hdtSpEq, fun k hk => hpre k hk (by omega)⟩)

public theorem cpc_dt_ctor_inhab_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hFindIdx : Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec) :
    ∀ xs m Q X, cpcDtCtorInhabSpec xs m Q X →
      Func.wp Γ cpc_dt_ctor_inhab_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, ctorSym, inhabMask, ⟨⟩⟩ m Q X
    ⟨mode, in0, nDecls, R, hpfm, hfit, hsymOk, hdtBase, hnDtEq, hdtFr, hcsLt, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hpb := probLayout_bounds hpfm.1; dsimp only at hpb
  let ph := probHdrAt in0
  let dtWordOff := ph.toWire.layout.dtOff / 4
  have hmPh := bytes_focus_probHdr hpfm.1.1 (by omega) hm
  have hpoolBaseEq := rawLocalPoolBase_prob_eq in0Ptr hpfm.1
  have hpoolLen := prob_pool_len_fit hpfm.1
  have hsymOffEq : ph.toWire.layout.symOff = 64 + 16 * ph.n_sorts.toNat := hpb.2.1
  have hcyrFit := prob_sym_rec_fit hpfm.1 hcsLt
  let cyr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat))
  have hmCyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat))
    hcyrFit (by omega) hm
  have hcyrOk := hsymOk ctorSym.toNat hcsLt
  have hcyrRecEq : symRecAt in0 (ph.toWire.layout.symOff + 16 * ctorSym.toNat) = cyr := by
    dsimp only [cyr]; rw [hsymOffEq]; congr 1; omega
  have hcyrArgBnd : cyr.arg_pool_off.toNat + (cyr.kind_arity >>> 8).toNat ≤
    ph.toWire.nPool.toNat := by
    have h1 := hcyrOk.2.2.2.1; rwa [hcyrRecEq] at h1
  have hcyrPoolLt : RawPoolLt in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat)
      (cyr.kind_arity >>> 8).toNat ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.2.2; rwa [hcyrRecEq] at h1
  have hcyrAddr :
      in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)) +
        (BitVec.setWidth 64 ctorSym <<< (4 : Nat)) =
      in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat)) := by
    rw [bv32_idx_shl4_eq, bv32_idx_shl4_eq, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc]
    congr 1; congr 1; omega
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_dt_ctor_inhab_body
  (try c0_hstraight)
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  (try c0_hstraight)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, fun h => absurd rfl h,
    by simpa [cpcBufs] using hhm.elim, ?_⟩
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmCyr
    (by dsimp [Arg.val]; exact congrArg (· + 4#64) hcyrAddr)
    (by rw [cyr.toBytes_length]; decide) (by rw [cyr.toBytes_length]; decide) cyr.slice_kind_arity
      ?_
  c0_hstraight
  let arW : BitVec 32 := cyr.kind_arity >>> 8
  refine wp_loop_inv (ts := [i32])
    (fun (j, ()) mL =>
      mL = m ∧ j.toNat ≤ arW.toNat ∧
      ∀ k < j.toNat,
        let argSid := u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + k)
        ∃ leafSid : Nat,
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid = some leafSid ∧
          let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat leafSid
          ((sp >>> 32) = 9#64 →
            let idx := rawDtFindDeclIdx in0 dtWordOff nDt.toNat (BitVec.setWidth 32 sp).toNat
            idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64))
    (fun (j, ()) _ => arW.toNat - j.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J (j, ()) mL ⟨hmEq, hjLe, hpre⟩ ih => ?_)
  subst hmEq; c0_hstraight
  refine wp_jnz_split' (fun hjltB => ?_) (fun hjgeB => ?_)
  · have hjLt : j.toNat < arW.toNat :=
      bv32_ult_true (by dsimp [Arg.val] at hjltB; exact hjltB)
    (try c0_hstraight)
    refine wp_load_bytes_off 12 rfl (by decide) hmCyr
      (by dsimp [Arg.val]; exact congrArg (· + 12#64) hcyrAddr)
      (by rw [cyr.toBytes_length]; decide) (by rw [cyr.toBytes_length]; decide)
        cyr.slice_arg_pool_off ?_
    (try c0_hstraight)
    have hcaIdx : (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat =
        cyr.arg_pool_off.toNat + j.toNat := by
      have := cyr.arg_pool_off.isLt; have := j.isLt
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
        bv32_setWidth64_toNat, bv32_setWidth64_toNat]
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, ph.toWire.layout.poolOff / 4, R, hpoolBaseEq, hfit,
      by rw [hcaIdx]; dsimp only [ph, arW] at hcyrArgBnd hjLt ⊢; omega, hhm.elim, ?_⟩
    (try c0_hstraight)
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    (try c0_hstraight)
    have hargW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
      rw [hcaIdx, ← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hargSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) <
          ph.toWire.nSorts.toNat := hcyrPoolLt j.toNat hjLt
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; rw [hargW]; exact hargSidLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    let argSid := u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat)
    let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat argSid
    have hspEq : rawSortPack in0 [] ph.n_sorts.toNat
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat = sp := by
      rw [hargW]; exact rawDtSortPack_in0 in0 [] hargSidLt
    rw [hspEq]
    c0_hstraight
    refine wp_loop_inv (ts := [i32, i64])
      (fun (curSid, curSp, ()) mW =>
        mW = mL ∧
        curSid.toNat < ph.toWire.nSorts.toNat ∧
        curSp = rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat ∧
        rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid =
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat curSid.toNat)
      (fun (curSid, _, ()) _ => curSid.toNat)
      (fun JW hJW => by
        c0_hfast_nogrp_nobound
        exact hJW (_, sp, ()) mL ⟨rfl, by rw [hargW]; exact hargSidLt,
          by rw [hargW], by rw [hargW]⟩)
      (fun JW (curSid, curSp, ()) mW ⟨hmWEq, hcurLt, hcurSp, hunwEq⟩ ihW => ?_)
    subst hmWEq; subst hcurSp; c0_hstraight
    refine wp_jnz_split' (fun harrB => ?_) (fun hnarrB => ?_)
    · have harr :
          (rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat >>> 32) = 4#64 :=
        of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at harrB; exact harrB)
      have hasrFit : 64 + 16 * curSid.toNat + 16 ≤ in0.length := by
        dsimp only [ph] at hcurLt; omega
      let asr := sortRecAt in0 (64 + 16 * curSid.toNat)
      have hmAsr := bytes_focus_sortRec (off := 64 + 16 * curSid.toNat) hasrFit (by omega) hhm.elim
      have hasrAddr :
          in0Ptr + 64#64 + (BitVec.setWidth 64 curSid <<< (4 : Nat)) =
            in0Ptr + BitVec.ofNat 64 (64 + 16 * curSid.toNat) := by
        rw [bv32_idx_shl4_eq, ptr_add_ofNat_assoc]
      (try c0_hstraight)
      refine wp_load_bytes_off 12 rfl (by decide) hmAsr
        (by dsimp [Arg.val]; exact congrArg (· + 12#64) hasrAddr)
        (by rw [asr.toBytes_length]; decide) (by rw [asr.toBytes_length]; decide) asr.slice_b ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hbLtB => ?_)
      have hbLt : asr.b.toNat < curSid.toNat :=
        bv32_ule_false (by dsimp [Arg.val] at hbLtB; exact hbLtB)
      (try c0_hstraight)
      refine wp_load_bytes_off 12 rfl (by decide) hmAsr
        (by dsimp [Arg.val]; exact congrArg (· + 12#64) hasrAddr)
        (by rw [asr.toBytes_length]; decide) (by rw [asr.toBytes_length]; decide) asr.slice_b ?_
      (try c0_hstraight)
      refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
        (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
      (try c0_hstraight)
      have hbLtSorts : asr.b.toNat < ph.toWire.nSorts.toNat := Nat.lt_trans hbLt hcurLt
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
      refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
        by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hbLtSorts,
        by simpa [cpcBufs] using hhm.elim, ?_⟩
      have hspNextEq : rawSortPack in0 [] ph.n_sorts.toNat asr.b.toNat =
          rawSortPack in0 in0 ph.toWire.nSorts.toNat asr.b.toNat :=
        rawDtSortPack_in0 in0 [] hbLtSorts
      rw [hspNextEq]
      have hunwStep : rawUnwrapArraySort in0 ph.toWire.nSorts.toNat curSid.toNat =
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat asr.b.toNat := by
        conv => lhs; unfold rawUnwrapArraySort
        dsimp only [asr] at hbLt ⊢; simp only [harr, ↓reduceIte, hbLt, ↓reduceDIte]
      c0_hfast_nogrp_nobound
      exact ihW (asr.b, rawSortPack in0 in0 ph.toWire.nSorts.toNat asr.b.toNat, ()) mW
        hbLt ⟨rfl, hbLtSorts, rfl, hunwEq.trans hunwStep⟩
    · have hnarr :
          (rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat >>> 32) ≠ 4#64 :=
        of_decide_eq_false
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hnarrB; exact hnarrB)
      have hunwDone : rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid =
          some curSid.toNat := by
        rw [hunwEq]; unfold rawUnwrapArraySort; simp [hnarr]
      let spLeaf := rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat
      c0_hstraight
      refine wp_join0_same
        ((spLeaf >>> 32) = 9#64 →
          let idx := rawDtFindDeclIdx in0 dtWordOff nDt.toNat (BitVec.setWidth 32 spLeaf).toNat
          idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64)
        (fun _ hjOk => by
          have hjSucc : (j + 1#32).toNat = j.toNat + 1 := by
            have := arW.isLt
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          c0_hfast_nogrp_nobound
          refine ih (j + 1#32, ()) mW (by dsimp only; rw [hjSucc]; omega)
            ⟨rfl, by rw [hjSucc]; omega, fun k hk => ?_⟩
          rw [hjSucc] at hk
          by_cases hkj : k < j.toNat
          · exact hpre k hkj
          · have heq : k = j.toNat := by omega
            subst heq; exact ⟨curSid.toNat, hunwDone, hjOk⟩)
        (fun _ hJ1 => by
          refine wp_jnz_split' (fun hdtB => ?_) (fun hndtB => ?_)
          · (try c0_hstraight)
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
            refine ⟨mode, in0, nDecls, R, hpfm, hfit, hdtBase, hnDtEq, hdtFr, hhm.elim, ?_⟩
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
              (fun hidxLtB => ?_)
            have hidxLt : (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                (BitVec.setWidth 32 spLeaf).toNat).toNat < 64 := by
              dsimp [Arg.val] at hidxLtB; simpa [BitVec.ule] using hidxLtB
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hbitB => ?_)
            have hbit1 : ((inhabMask >>> (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                (BitVec.setWidth 32 spLeaf).toNat).toNat) &&& 1#64) = 1#64 := by
              have hne : ((inhabMask >>> (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                  (BitVec.setWidth 32 spLeaf).toNat).toNat) &&& 1#64) ≠ 0#64 := by
                dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hbitB
                have h0 := of_decide_eq_false hbitB
                rwa [Nat.mod_eq_of_lt hidxLt] at h0
              have hmod : ((inhabMask >>> (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                  (BitVec.setWidth 32 spLeaf).toNat).toNat) &&& 1#64).toNat ≤ 1 := by
                rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod _ 1]; omega
              apply BitVec.eq_of_toNat_eq
              have hnz : ((inhabMask >>> (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                  (BitVec.setWidth 32 spLeaf).toNat).toNat) &&& 1#64).toNat ≠ 0 :=
                fun hz => hne (BitVec.eq_of_toNat_eq hz)
              rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
            c0_hfast_nogrp_nobound
            exact hJ1 fun _ => ⟨hidxLt, hbit1⟩
          · have hndt : (spLeaf >>> 32) ≠ 9#64 := by
              dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hndtB
              exact of_decide_eq_false hndtB
            c0_hfast_nogrp_nobound
            exact hJ1 fun h => absurd h hndt)
  · have hjGe : arW.toNat ≤ j.toNat :=
      bv32_ult_false (by dsimp [Arg.val] at hjgeB; exact hjgeB)
    have hjEq : j.toNat = arW.toNat := by omega
    c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr rfl) (fun _ k hk => hpre k (by
      have h1 : j.toNat = (cyr.kind_arity >>> 8).toNat := hjEq
      have h2 : (cyr.kind_arity >>> 8).toNat =
          ((symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
            ctorSym.toNat))).kind_arity >>> 8).toNat := rfl
      omega))

/-! ## 3. `cpc_validate_dt` WP Proof -/

private theorem dt_succ64_lt {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem dt_succ32_lt {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem dt_r01_eq1_of_eq0_false {r : BitVec 64} (hr01 : r = 0#64 ∨ r = 1#64)
    (hB : (Arg.var (t := .bool) ((r == 0#64), ()).fst).val = false) : r = 1#64 := by
  rcases hr01 with rfl | rfl
  · exact False.elim (by simp [Arg.val] at hB)
  · rfl

private theorem dt_r01_eq1_of_ne0_true {r : BitVec 64} (hr01 : r = 0#64 ∨ r = 1#64)
    (hB : (Arg.var (t := .bool) ((r != 0#64), ()).fst).val = true) : r = 1#64 := by
  rcases hr01 with rfl | rfl
  · exact False.elim (by simp [Arg.val] at hB)
  · rfl

private theorem dt_ctor_words_at {in0 : List UInt8} {dtWordOff nDt pCur : Nat} {cw : DtCtorWire}
    (hnd32 : nDt < 2 ^ 32) (hfit : pCur + 2 + cw.selSyms.size ≤ nDt)
    (hw0 : (rawDtWords in0 dtWordOff nDt)[pCur]'(by rw [rawDtWords_size]; omega) = cw.ctorSym)
    (hw1 : (rawDtWords in0 dtWordOff nDt)[pCur + 1]'(by rw [rawDtWords_size]; omega) =
      UInt32.ofNat cw.selSyms.size)
    (hws : ∀ j (hj : j < cw.selSyms.size),
      (rawDtWords in0 dtWordOff nDt)[pCur + 2 + j]'(by rw [rawDtWords_size]; omega) =
        cw.selSyms[j]'hj) :
    u32AtBytes in0 (dtWordOff + pCur) = cw.ctorSym.toNat ∧
    u32AtBytes in0 (dtWordOff + pCur + 1) = cw.selSyms.size ∧
    (∀ j (hj : j < cw.selSyms.size),
      u32AtBytes in0 (dtWordOff + pCur + 2 + j) = (cw.selSyms[j]'hj).toNat) := by
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · have h1 := rawDtWords_get in0 dtWordOff nDt pCur (by omega)
    rw [← h1]; exact congrArg UInt32.toNat hw0
  · have h1 := rawDtWords_get in0 dtWordOff nDt (pCur + 1) (by omega)
    rw [Nat.add_assoc, ← h1, congrArg UInt32.toNat hw1]
    exact UInt32.toNat_ofNat_of_lt (show cw.selSyms.size < 2 ^ 32 by omega)
  · have h1 := rawDtWords_get in0 dtWordOff nDt (pCur + 2 + j) (by omega)
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc pCur 2 j, ← h1]
    exact congrArg UInt32.toNat (hws j hj)

private theorem dt_masks_step {in0 : List UInt8} {dtWordOff nDt r0 : Nat}
    {dts : Array DtDeclWire} {masks : Nat → BitVec 64} {inhabMask nextMask : BitVec 64}
    (hmaskR : masks r0 = inhabMask)
    (hmasksOk : ∀ r < r0, ∀ i (hi : i < dts.size),
      ((masks (r + 1) >>> i) &&& 1#64) = 1#64 → ((masks r >>> i) &&& 1#64) = 1#64 ∨
        ∃ cw ∈ (dts[i]'hi).ctors.toList,
          RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r))
    (hnextOk : ∀ i (hi : i < dts.size),
      ((nextMask >>> i) &&& 1#64) = 1#64 → ((inhabMask >>> i) &&& 1#64) = 1#64 ∨
        ∃ cw ∈ (dts[i]'hi).ctors.toList,
          RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat inhabMask) :
    let masks' := fun r => if r = r0 + 1 then nextMask else masks r
    masks' 0 = masks 0 ∧ masks' (r0 + 1) = nextMask ∧
    ∀ r < r0 + 1, ∀ i (hi : i < dts.size),
      ((masks' (r + 1) >>> i) &&& 1#64) = 1#64 → ((masks' r >>> i) &&& 1#64) = 1#64 ∨
        ∃ cw ∈ (dts[i]'hi).ctors.toList,
          RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks' r) := by
  refine ⟨by simp, by simp, fun r hr i hi hbit => ?_⟩
  by_cases hrr : r < r0
  · have hne1 : r + 1 ≠ r0 + 1 := by omega
    have hne2 : r ≠ r0 + 1 := by omega
    simp only [hne1, hne2, ↓reduceIte] at hbit ⊢; exact hmasksOk r hrr i hi hbit
  · have heq : r = r0 := by omega
    rw [heq] at hbit ⊢
    have hne2 : r0 ≠ r0 + 1 := by omega
    simp only [↓reduceIte, hne2] at hbit ⊢
    rw [hmaskR]; exact hnextOk i hi hbit

private def DtDeclOkAt (in0 : List UInt8) (dtWordOff nDt i : Nat) (dw : DtDeclWire) : Prop :=
  let ph := probHdrAt in0
  0 < dw.ctors.size ∧ dw.sortId.toNat < ph.toWire.nSorts.toNat ∧
  let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat
  (sp >>> 32) = 9#64 ∧
  let dtId := (BitVec.setWidth 32 sp).toNat
  rawDtFindDeclIdx in0 dtWordOff nDt dtId = BitVec.ofNat 64 i ∧
  ∀ cw ∈ dw.ctors.toList, RawDtCtorOk in0 dtWordOff nDt dtId cw

private def DtNextMaskOk (in0 : List UInt8) (dtWordOff nDt : Nat) (dts : Array DtDeclWire)
    (inhabMask nm : BitVec 64) : Prop :=
  ∀ i (hi : i < dts.size), ((nm >>> i) &&& 1#64) = 1#64 →
    ((inhabMask >>> i) &&& 1#64) = 1#64 ∨
      ∃ cw ∈ (dts[i]'hi).ctors.toList,
        RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat inhabMask

private theorem dt_prefix_push {n : Nat} {P : Nat → Prop} (hpre : ∀ k < n, P k) (hcur : P n) :
    ∀ k < n + 1, P k := fun k hk => by
  by_cases hlt : k < n
  · exact hpre k hlt
  · have : k = n := by omega
    subst this; exact hcur

public theorem cpc_validate_dt_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hDeclCnt : Γ.Has "cpc_dt_decl_count" cpcDtDeclCountSpec)
    (hFindIdx : Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec)
    (hCheckCtor : Γ.Has "cpc_dt_check_ctor" cpcDtCheckCtorSpec)
    (hCtorInhab : Γ.Has "cpc_dt_ctor_inhab" cpcDtCtorInhabSpec) :
    ∀ xs m Q X, cpcValidateDtSpec xs m Q X →
      Func.wp Γ cpc_validate_dt_body xs m Q X := by
  rintro ⟨in0Ptr, ⟨⟩⟩ m Q X ⟨mode, in0, R, hpfm, hfit, hsortOk, hsymOk, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdtBnd := probLayout_dt_bounds hpfm.1; dsimp only at hdtBnd
  let ph := probHdrAt in0; let dtWordOff := ph.toWire.layout.dtOff / 4
  have hdtBase4 : in0Ptr + BitVec.ofNat 64 ph.toWire.layout.dtOff =
      in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) := by
    dsimp only [ph, dtWordOff]; congr 1; congr 1; omega
  have hdtLen : 4 * (dtWordOff + ph.n_dt.toNat) ≤ in0.length := by
    dsimp only [ph, dtWordOff]; change 4 * (_ + (probHdrAt in0).toWire.nDt.toNat) ≤ _; omega
  have hmPh := bytes_focus_probHdr hpfm.1.1 (by omega) hm
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → RawDtTableOk in0) → Q (r, ()) m) := hQ
  clear hm hQ; unfold Func.wp cpc_validate_dt_body
  -- Phase A
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨mode, in0, R, hpfm, hfit, hhm.elim, ?_⟩; (try c0_hstraight)
  refine wp_load_hdr64_u32 36 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_dt ph) ?_
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDeclCnt
  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, hdtLen, hhm.elim, fun nDeclsW hdtFrW => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hndOkB => ?_)
  have hndNe : nDeclsW ≠ 0xFFFFFFFFFFFFFFFF#64 := beq_eq_false_iff_ne.mp hndOkB
  rcases hdtFrW hndNe with ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩
  let ws := rawDtWords in0 dtWordOff ph.n_dt.toNat
  have hwsSz : ws.size = ph.n_dt.toNat := rawDtWords_size in0 dtWordOff ph.n_dt.toNat
  have hdtAt0 := dtDeclsAt_of_decodeDtTable ws dts hdec; c0_hstraight
  refine wp_loop_inv (ts := [i32])
    (fun (s, ()) mB => mB = m ∧ s.toNat ≤ ph.n_sorts.toNat ∧
      ∀ k < s.toNat, let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat k
        (sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
          (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64)
    (fun (s, ()) _ => ph.n_sorts.toNat - s.toNat)
    (fun JB hJB => by
      c0_hfast_nogrp_nobound
      exact hJB (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JB (s, ()) mB ⟨hmB, hsLe, hpreS⟩ ihB => ?_)
  subst hmB; (try c0_hstraight)
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_; c0_hstraight
  refine wp_jnz_split' (fun hsltB => ?_) (fun hsgeB => ?_)
  · have hsLt : s.toNat < ph.n_sorts.toNat := bv32_ult_true hsltB; (try c0_hstraight)
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hsLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat s.toNat
    rw [show rawSortPack in0 [] ph.n_sorts.toNat s.toNat = sp from rawDtSortPack_in0 in0 [] hsLt]
    c0_hstraight
    refine wp_join0_same ((sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
        (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64)
      (fun _ hsOk => by
        have hsSucc : (s + 1#32).toNat = s.toNat + 1 :=
          dt_succ32_lt (by have := ph.n_sorts.isLt; omega)
        c0_hfast_nogrp_nobound
        exact ihB (s + 1#32, ()) mB (by dsimp only; rw [hsSucc]; omega)
          ⟨rfl, by rw [hsSucc]; omega, by rw [hsSucc]; exact dt_prefix_push hpreS hsOk⟩)
      (fun _ hJ1 => by
        refine wp_jnz_split' (fun _ => ?_) (fun hndtB => ?_)
        · (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
          refine ⟨mode, in0, nDeclsW.toNat, R, hpfm, hfit, rfl, rfl,
            ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hhm.elim, ?_⟩; c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hneB => ?_)
          c0_hfast_nogrp_nobound; exact hJ1 fun _ => beq_eq_false_iff_ne.mp hneB
        · c0_hfast_nogrp_nobound; exact hJ1 fun h => absurd h (beq_eq_false_iff_ne.mp hndtB))
  · have hsGe : ph.n_sorts.toNat ≤ s.toNat :=
    bv32_ult_false (by dsimp [Arg.val] at hsgeB; exact hsgeB)
    have hallSortsDecl : ∀ k < ph.toWire.nSorts.toNat,
        let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat k
        (sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
          (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64 := fun k hk =>
      hpreS k (by have hns : ph.n_sorts.toNat = ph.toWire.nSorts.toNat := rfl; omega)
    -- Phase C: validate every declaration & constructor
    c0_hstraight
    refine wp_loop_inv (ts := [i64, i64])
      (fun (pos, dIdx, ()) mC => mC = mB ∧ pos.toNat ≤ ph.n_dt.toNat ∧ dIdx.toNat ≤ dts.size ∧
        DtDeclsAt ws pos.toNat (dts.toList.drop dIdx.toNat) ph.n_dt.toNat ∧
        ∀ i (hi : i < dts.size), i < dIdx.toNat →
          DtDeclOkAt in0 dtWordOff ph.n_dt.toNat i (dts[i]'hi))
      (fun (pos, _, ()) _ => ph.n_dt.toNat - pos.toNat)
      (fun JC hJC => by
        c0_hfast_nogrp_nobound
        exact hJC (0#64, 0#64, ()) mB ⟨rfl, Nat.zero_le _, Nat.zero_le _,
          by simp [← hwsSz]; exact hdtAt0, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun JC (pos, dIdx, ()) mC ⟨hmC, hposLe, hdLe, hremAt, hpreD⟩ ihC => ?_)
    subst hmC; c0_hstraight
    refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
    · have hposLt : pos.toNat < ph.n_dt.toNat :=
        bv64_ult_sw32_true (by dsimp [Arg.val] at hltB; exact hltB)
      have hdLt := dt_drop_lt_of_pos_lt hposLt hremAt
      rw [List.drop_eq_getElem_cons (by simpa using hdLt)] at hremAt
      let dw := dts[dIdx.toNat]'hdLt
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      rw [hwsSz] at h2ws
      have h2dt : pos.toNat + 2 ≤ ph.n_dt.toNat := h2ws
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := by
        have := ph.n_dt.isLt; exact bv64_add1_val_toNat (by omega)
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := by
        have := ph.n_dt.isLt; exact bv64_add2_val_toNat (by omega)
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by omega, hhm.elim, ?_⟩
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hposAdd1]; omega, hhm.elim, ?_⟩
      (try c0_hstraight)
      refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
        (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
      c0_hstraight
      let sidW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos.toNat))
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hsidNat : sidW.toNat = dw.sortId.toNat := dt_word_eq_u32 (by omega) hws0
      have hncNat : nCtorsW.toNat = dw.ctors.size := dt_nctors_eq (by omega) hws1 hctAt
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsidLtB => ?_)
      have hsidLt : dw.sortId.toNat < ph.toWire.nSorts.toNat := by
        have h1 := bv32_ule_false (by dsimp [Arg.val] at hsidLtB; exact hsidLtB)
        change sidW.toNat < ph.n_sorts.toNat at h1; rwa [hsidNat] at h1
      (try c0_hstraight)
      refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
        (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
      refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
        by simp only [rawSortBound, Bool.false_eq_true,
          ↓reduceIte]; change sidW.toNat < _; rw [hsidNat]; exact hsidLt,
        by simpa [cpcBufs] using hhm.elim, ?_⟩
      let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat
      rw [show rawSortPack in0 [] ph.n_sorts.toNat sidW.toNat = sp by
        rw [hsidNat]; exact rawDtSortPack_in0 in0 [] hsidLt]
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htagB => ?_)
      have htag : (sp >>> 32) = 9#64 := by
        simpa [BitVec.ushiftRight_eq'] using bne_eq_false_iff_eq.mp htagB
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
      refine ⟨mode, in0, nDeclsW.toNat, R, hpfm, hfit, rfl, rfl,
        ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hhm.elim, ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfindB => ?_)
      have hfindEq : rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat (BitVec.setWidth 32 sp).toNat =
          BitVec.ofNat 64 dIdx.toNat := by
        have heq := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfindB; exact hfindB)
        rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      c0_hstraight
      refine wp_loop_inv (ts := [i64, i32])
        (fun (pCur, c, ()) mI => mI = mC ∧ pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
          DtCtorsAt ws pCur.toNat (dw.ctors.toList.drop c.toNat) mid ∧
          ∀ k (hk : k < dw.ctors.size), k < c.toNat → RawDtCtorOk in0 dtWordOff ph.n_dt.toNat
            (BitVec.setWidth 32 sp).toNat (dw.ctors[k]'hk))
        (fun (_, c, ()) _ => dw.ctors.size - c.toNat)
        (fun JI hJI => by
          c0_hfast_nogrp_nobound
          exact hJI (pos + (2 : Val i64), 0#32, ()) mC
            ⟨rfl, by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
              by rw [hposAdd2]; simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                List.drop_zero]; exact hctAt,
              fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        (fun JI (pCur, c, ()) mI ⟨hmI, hpLeM, hcLe, hcremAt, hpreC⟩ ihI => ?_)
      subst hmI; c0_hstraight
      refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
      · have hcLt : c.toNat < dw.ctors.size := by
          have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB)
          change c.toNat < nCtorsW.toNat at h1; omega
        rw [List.drop_eq_getElem_cons (by simpa using hcLt)] at hcremAt
        let cw := dw.ctors[c.toNat]'hcLt
        rcases hcremAt with ⟨m2, ⟨hcwFit, hcw0, hcw1, hcwsel, rfl⟩, hcrestAt⟩
        rw [hwsSz] at hcwFit
        have hcwFitDt : pCur.toNat + 2 + cw.selSyms.size ≤ ph.n_dt.toNat := hcwFit
        have hmidLe : mid ≤ ph.n_dt.toNat := by have := dtDeclsAt_pos_le hrestAt; omega
        have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := by
          have := ph.n_dt.isLt; exact bv64_add1_val_toNat (by omega)
        have hcwWords := dt_ctor_words_at ph.n_dt.isLt hcwFitDt hcw0 hcw1 hcwsel
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCheckCtor
        refine ⟨mode, in0, nDeclsW.toNat, cw, R, hpfm, hfit, hsymOk, rfl, rfl,
          ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hcwFitDt,
          hcwWords.1, hcwWords.2.1, hcwWords.2.2, hhm.elim, fun rC hrC01 hrCOk => ?_⟩
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrC1B => ?_)
        have hcwOk := hrCOk (dt_r01_eq1_of_eq0_false hrC01 hrC1B)
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
        refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hpAdd1]; omega, hhm.elim, ?_⟩
        let nSelsW : BitVec 32 :=
          BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
        have hnsEq : nSelsW.toNat = cw.selSyms.size := dt_nsels_eq hcwFitDt hcw1
        have hpNext := dt_pcur_next (nDt := ph.n_dt) (pCur := pCur) (nSelsW := nSelsW)
          hcwFitDt hnsEq
        have hcSucc : (c + 1#32).toNat = c.toNat + 1 :=
          dt_succ32_lt (by have := nCtorsW.isLt; omega)
        c0_hfast_nogrp_nobound
        exact ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, c + 1#32, ()) mI
          (by dsimp only; rw [hcSucc]; omega)
          ⟨rfl, by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1, by rw [hcSucc]; omega,
            by rw [hpNext, hcSucc]; exact hcrestAt, fun k hk hkc' =>
              dt_prefix_push (P :=
                fun j => ∀ hj : j < dw.ctors.size, RawDtCtorOk in0 dtWordOff ph.n_dt.toNat
                (BitVec.setWidth 32 sp).toNat (dw.ctors[j]'hj)) (fun j hj hjl => hpreC j hjl hj)
                (fun _ => hcwOk) k (by rw [hcSucc] at hkc'; exact hkc') hk⟩
      · have hcGe : dw.ctors.size ≤ c.toNat := by
          have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB)
          change nCtorsW.toNat ≤ c.toNat at h1; omega
        have hdropNil : dw.ctors.toList.drop c.toNat = [] :=
          by rw [List.drop_eq_nil_iff]; simp; omega
        rw [hdropNil] at hcremAt
        have hpMid : pCur.toNat = mid := hcremAt.1.symm
        have hposLtMid : pos.toNat < mid := by have := (dtCtorsAt_pos_le hctAt).1; omega
        have hdSucc : (dIdx + 1#64).toNat = dIdx.toNat + 1 := dt_succ64_lt (by omega)
        have hallCtors : ∀ cw ∈ dw.ctors.toList,
            RawDtCtorOk in0 dtWordOff ph.n_dt.toNat (BitVec.setWidth 32 sp).toNat cw :=
              fun cw hmem => by
          rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
          exact hpreC k (by simpa using hk) (by simp at hk; omega)
        c0_hfast_nogrp_nobound
        exact ihC (pCur, dIdx + 1#64, ()) mI (by dsimp only; omega)
          ⟨rfl, by have := dtDeclsAt_pos_le hrestAt; omega, by rw [hdSucc]; omega,
            by rw [hpMid, hdSucc]; exact hrestAt, fun i hi hid' =>
              dt_prefix_push (P := fun j => ∀ hj : j < dts.size,
                  DtDeclOkAt in0 dtWordOff ph.n_dt.toNat j (dts[j]'hj))
                (fun j hj hjl => hpreD j hjl hj)
                (fun _ => ⟨hctorsPos dw (Array.mem_toList_iff.mpr (Array.getElem_mem hdLt)),
                  hsidLt, htag, hfindEq, hallCtors⟩)
                i (by rw [hdSucc] at hid'; exact hid') hi⟩
    · -- Phase C ends; Phase D: constructive inhabitation fixed-point
      have hposGe : ph.n_dt.toNat ≤ pos.toNat :=
        bv64_ult_sw32_false (by dsimp [Arg.val] at hgeB; exact hgeB)
      have hposEq : pos.toNat = ph.n_dt.toNat := by omega
      have hremEnd : DtDeclsAt ws ph.n_dt.toNat (dts.toList.drop dIdx.toNat) ph.n_dt.toNat := by
        simpa [hposEq] using hremAt
      have hdEqSz := dt_drop_eq_of_pos_eq hdLe hwsSz hremEnd
      have hallDeclsOk : ∀ i (hi : i < dts.size),
          DtDeclOkAt in0 dtWordOff ph.n_dt.toNat i (dts[i]'hi) :=
        fun i hi => hpreD i hi (by omega)
      c0_hstraight
      refine wp_loop_inv (ts := [i64, i64])
        (fun (inhabMask, round, ()) mD => mD = mC ∧ round.toNat ≤ dts.size ∧
          ∃ masks : Nat → BitVec 64, masks 0 = 0#64 ∧ masks round.toNat = inhabMask ∧
            ∀ r < round.toNat,
              DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts (masks r) (masks (r + 1)))
        (fun (_, round, ()) _ => dts.size - round.toNat)
        (fun JD hJD => by
          c0_hfast_nogrp_nobound
          exact hJD (0#64, 0#64, ()) mC ⟨rfl, Nat.zero_le _, fun _ => 0#64, rfl, rfl,
            fun _ hr => absurd hr (Nat.not_lt_zero _)⟩)
        (fun JD (inhabMask, round, ()) mD ⟨hmD, hrLe, masks, hmask0, hmaskR, hmasksOk⟩ ihD => ?_)
      subst hmD; c0_hstraight
      refine wp_jnz_split' (fun hrltB => ?_) (fun hrgeB => ?_)
      · have hrLt : round.toNat < dts.size := by
          dsimp [Arg.val] at hrltB; rw [hdtsSz]; simpa [BitVec.ult] using hrltB
        c0_hstraight
        refine wp_loop_inv (ts := [i64, i64, i64])
          (fun (nextMask, rpos, rd, ()) mR => mR = mD ∧ rpos.toNat ≤ ph.n_dt.toNat ∧
            rd.toNat ≤ dts.size ∧ DtDeclsAt ws rpos.toNat (dts.toList.drop rd.toNat) ph.n_dt.toNat ∧
            DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nextMask)
          (fun (_, rpos, _, ()) _ => ph.n_dt.toNat - rpos.toNat)
          (fun JR hJR => by
            c0_hfast_nogrp_nobound
            exact hJR (inhabMask, 0#64, 0#64, ()) mD ⟨rfl, Nat.zero_le _, Nat.zero_le _,
              by simp [← hwsSz]; exact hdtAt0, fun _ _ h => Or.inl h⟩)
          (fun JR (nextMask, rpos, rd, ()) mR ⟨hmR, hrpLe, hrdLe, hrremAt, hnextOk⟩ ihR => ?_)
        subst hmR; c0_hstraight
        refine wp_jnz_split' (fun hrpltB => ?_) (fun hrpgeB => ?_)
        · have hrpLt : rpos.toNat < ph.n_dt.toNat :=
            bv64_ult_sw32_true (by dsimp [Arg.val] at hrpltB; exact hrpltB)
          have hrdLt := dt_drop_lt_of_pos_lt hrpLt hrremAt
          rw [List.drop_eq_getElem_cons (by simpa using hrdLt)] at hrremAt
          let dw := dts[rd.toNat]'hrdLt
          rcases hrremAt with ⟨_, _, hws1, mid, hctAt, hrestAt⟩
          have hrpAdd1 : (rpos + (1 : Val i64)).toNat = rpos.toNat + 1 := by
            have := ph.n_dt.isLt; exact bv64_add1_val_toNat (by omega)
          have hrpAdd2 : (rpos + (2 : Val i64)).toNat = rpos.toNat + 2 := by
            have := ph.n_dt.isLt; exact bv64_add2_val_toNat (by omega)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
          refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hrpAdd1]; omega, hhm.elim, ?_⟩
          let nCtorsW : BitVec 32 :=
            BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (rpos + (1 : Val i64)).toNat))
          have hncNat : nCtorsW.toNat = dw.ctors.size := dt_nctors_eq (by omega) hws1 hctAt
          c0_hstraight
          refine wp_loop_inv (ts := [i64, i64, i32])
            (fun (nm, pCur, c, ()) mI => mI = mR ∧ pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
              DtCtorsAt ws pCur.toNat (dw.ctors.toList.drop c.toNat) mid ∧
              DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm)
            (fun (_, _, c, ()) _ => dw.ctors.size - c.toNat)
            (fun JI hJI => by
              c0_hfast_nogrp_nobound
              exact hJI (nextMask, rpos + (2 : Val i64), 0#32, ()) mR
                ⟨rfl, by rw [hrpAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
                  by rw [hrpAdd2]; simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                    List.drop_zero]; exact hctAt,
                  hnextOk⟩)
            (fun JI (nm, pCur, c, ()) mI ⟨hmI, hpLeM, hcLe, hcremAt, hnmOk⟩ ihI => ?_)
          subst hmI; c0_hstraight
          refine wp_jnz_split' (fun hcltB => ?_) (fun hcgeB => ?_)
          · have hcLt : c.toNat < dw.ctors.size := by
              have h1 := bv32_ult_true (by dsimp [Arg.val] at hcltB; exact hcltB)
              change c.toNat < nCtorsW.toNat at h1; omega
            rw [List.drop_eq_getElem_cons (by simpa using hcLt)] at hcremAt
            let cw := dw.ctors[c.toNat]'hcLt
            rcases hcremAt with ⟨m2, ⟨hcwFit, hcw0, hcw1, _, rfl⟩, hcrestAt⟩
            rw [hwsSz] at hcwFit
            have hcwFitDt : pCur.toNat + 2 + cw.selSyms.size ≤ ph.n_dt.toNat := hcwFit
            have hmidLe : mid ≤ ph.n_dt.toNat := by have := dtDeclsAt_pos_le hrestAt; omega
            have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := by
              have := ph.n_dt.isLt; exact bv64_add1_val_toNat (by omega)
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
            refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by omega, hhm.elim, ?_⟩
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
            refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, by rw [hpAdd1]; omega, hhm.elim, ?_⟩
            let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pCur.toNat))
            let nSelsW : BitVec 32 :=
              BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
            have hctorNat : ctorW.toNat = cw.ctorSym.toNat := dt_word_eq_u32 (by omega) hcw0
            have hnsEq : nSelsW.toNat = cw.selSyms.size := dt_nsels_eq hcwFitDt hcw1
            have hcsLt : ctorW.toNat < ph.toWire.nSyms.toNat := by
              rw [hctorNat]
              rcases hallDeclsOk rd.toNat hrdLt with ⟨_, _, _, _, hctors⟩
              exact (hctors cw (Array.mem_toList_iff.mpr (Array.getElem_mem hcLt))).1
            c0_hstraight
            refine wp_join_state (ts := [i64]) (fun nm' : BitVec 64 => (nm', ()))
              (fun nm' m' => m' = mI ∧ DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm')
              (fun _ nm' m' ⟨hmEq1, hnm'Ok⟩ => by
                subst hmEq1; dsimp only [Blocks.get]
                have hpNext := dt_pcur_next (nDt := ph.n_dt) (pCur := pCur) (nSelsW := nSelsW)
                  hcwFitDt hnsEq
                have hcSucc : (c + 1#32).toNat = c.toNat + 1 :=
                  dt_succ32_lt (by have := nCtorsW.isLt; omega)
                c0_hfast_nogrp_nobound
                exact ihI (nm', pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, c + 1#32, ()) m'
                  (by dsimp only; rw [hcSucc]; omega)
                  ⟨rfl, by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1, by rw [hcSucc]; omega,
                    by rw [hpNext, hcSucc]; exact hcrestAt, hnm'Ok⟩)
              (fun J1 hJ1 => by
                refine wp_jnz_split' (fun _ => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJ1 nm mI ⟨rfl, hnmOk⟩)
                refine wp_join_state (ts := [i64]) (fun nm' : BitVec 64 => (nm', ()))
                  (fun nm' m' => m' = mI ∧
                    DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm')
                  (fun _ nm' m' h => by c0_hfast_nogrp_nobound; exact hJ1 nm' m' h)
                  (fun J2 hJ2 => by
                    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val];
                    apply hCtorInhab
                    refine ⟨mode, in0, nDeclsW.toNat, R, hpfm, hfit, hsymOk, rfl, rfl,
                      ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hcsLt, hhm.elim,
                        fun rIn hrIn01 hrInOk => ?_⟩
                    c0_hstraight
                    refine wp_jnz_split' (fun hrIn1B => ?_) (fun _ => by
                      c0_hfast_nogrp_nobound; exact hJ2 nm mI ⟨rfl, hnmOk⟩)
                    have hcwInhab : RawDtCtorInhab in0 dtWordOff ph.n_dt.toNat cw.ctorSym.toNat
                      inhabMask :=
                      hctorNat ▸ hrInOk (dt_r01_eq1_of_ne0_true hrIn01 hrIn1B)
                    c0_hfast_nogrp_nobound
                    refine hJ2 (nm ||| (1#64 <<< (rd.toNat % 64))) mI ⟨rfl, fun i hi hbit => ?_⟩
                    rw [Nat.mod_eq_of_lt (by omega : rd.toNat < 64)] at hbit
                    rcases (bv64_bit_or_shl nm (by omega)).mp hbit with hprev | heq
                    · exact hnmOk i hi hprev
                    · right; subst heq;
                      exact ⟨cw, Array.mem_toList_iff.mpr (Array.getElem_mem hcLt), hcwInhab⟩))
          · have hcGe : dw.ctors.size ≤ c.toNat := by
              have h1 := bv32_ult_false (by dsimp [Arg.val] at hcgeB; exact hcgeB)
              change nCtorsW.toNat ≤ c.toNat at h1; omega
            have hdropNil : dw.ctors.toList.drop c.toNat = [] :=
              by rw [List.drop_eq_nil_iff]; simp; omega
            rw [hdropNil] at hcremAt
            have hpMid : pCur.toNat = mid := hcremAt.1.symm
            have hrpLtMid : rpos.toNat < mid := by have := (dtCtorsAt_pos_le hctAt).1; omega
            have hrdSucc : (rd + 1#64).toNat = rd.toNat + 1 := dt_succ64_lt (by omega)
            c0_hfast_nogrp_nobound
            exact ihR (nm, pCur, rd + 1#64, ()) mI (by dsimp only; omega)
              ⟨rfl, by have := dtDeclsAt_pos_le hrestAt; omega, by rw [hrdSucc]; omega,
                by rw [hpMid, hrdSucc]; exact hrestAt, hnmOk⟩
        · have hrpGe : ph.n_dt.toNat ≤ rpos.toNat :=
            bv64_ult_sw32_false (by dsimp [Arg.val] at hrpgeB; exact hrpgeB)
          have hrSucc : (round + 1#64).toNat = round.toNat + 1 := dt_succ64_lt (by omega)
          have hms := dt_masks_step hmaskR hmasksOk hnextOk
          c0_hfast_nogrp_nobound
          exact ihD (nextMask, round + 1#64, ()) mR (by dsimp only; rw [hrSucc]; omega)
            ⟨rfl, by rw [hrSucc]; omega,
              (fun r => if r = round.toNat + 1 then nextMask else masks r),
              by rw [hms.1, hmask0], by rw [hrSucc]; exact hms.2.1,
              by rw [hrSucc]; exact hms.2.2⟩
      · have hrGe : dts.size ≤ round.toNat := by
          dsimp [Arg.val] at hrgeB; rw [hdtsSz]; simpa [BitVec.ult] using hrgeB
        have hrEq : round.toNat = dts.size := by omega
        have hmaskEnd : masks dts.size = inhabMask := hrEq ▸ hmaskR
        have mkFinal : (∀ i < dts.size, ((inhabMask >>> i) &&& 1#64) = 1#64) → Q (1#64, ()) mD :=
          fun hall => hhQ.elim 1#64 (Or.inr rfl) fun _ =>
            ⟨dts, hdec, by omega, hallSortsDecl, hallDeclsOk, masks, hmask0,
              fun r hr => hmasksOk r (by omega), fun i hi => hmaskEnd ▸ hall i hi⟩
        refine wp_jnz_split' (fun hzeroB => ?_) (fun _ => ?_)
        · have hnd0 : dts.size = 0 := by
            have heq : nDeclsW = 0#64 := beq_iff_eq.mp hzeroB
            rw [hdtsSz, heq]; rfl
          c0_hfast_nogrp_nobound; exact mkFinal fun i hi => absurd hi (by omega)
        · c0_hstraight
          refine wp_jnz_split' (fun h64B => ?_) (fun hlt64B => ?_)
          · have hnd64 : dts.size = 64 := by
              have heq : nDeclsW = 64#64 := beq_iff_eq.mp h64B
              rw [hdtsSz, heq]; rfl
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m' => m' = mD ∧ Q (r, ()) mD)
              (fun _ r m' ⟨hm', hq⟩ => by subst hm'; c0_hfast_nogrp_nobound; exact hq)
              (fun JT hJT => by
                c0_hstraight
                refine wp_jnz_split' (fun hallB => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJT 0#64 mD ⟨rfl, herr0⟩)
                have hall : inhabMask = 0xFFFFFFFFFFFFFFFF#64 := beq_iff_eq.mp hallB
                c0_hfast_nogrp_nobound
                exact hJT 1#64 mD ⟨rfl,
                  mkFinal fun i hi => by rw [hall]; exact bv64_bit_allOnes (by omega)⟩)
          · have hne64 : dts.size ≠ 64 := fun h =>
              beq_eq_false_iff_ne.mp hlt64B (BitVec.eq_of_toNat_eq (by rw [← hdtsSz, h]; rfl))
            have hlt64 : dts.size < 64 := by omega
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m' => m' = mD ∧ Q (r, ()) mD)
              (fun _ r m' ⟨hm', hq⟩ => by subst hm'; c0_hfast_nogrp_nobound; exact hq)
              (fun JT hJT => by
                c0_hstraight
                refine wp_jnz_split' (fun hmaskB => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJT 0#64 mD ⟨rfl, herr0⟩)
                have hmaskEq : inhabMask = (1#64 <<< dts.size) - 1#64 := by
                  have heq : inhabMask = (1#64 <<< (nDeclsW.toNat % 64)) - 1#64 :=
                    beq_iff_eq.mp hmaskB
                  rw [Nat.mod_eq_of_lt (by omega), ← hdtsSz] at heq; exact heq
                c0_hfast_nogrp_nobound
                exact hJT 1#64 mD ⟨rfl,
                  mkFinal fun i hi => by rw [hmaskEq]; exact bv64_bit_mask_lt hlt64 hi⟩)

/-! ## 4. Pure Soundness Bridge: `RawDtTableOk → dtDeclsWfWithTablesB = true` (`S4-04`) -/

/-- Extended `SmtSort` packing matching `cpc_sort_pack` (includes `Real` and `DT`). -/
@[expose] public def extSortPack : SmtSort → BitVec 64
  | .bool => 0#64
  | .int => 0x0000000100000000#64
  | .real => 0x0000000200000000#64
  | .bv w => (3#64 <<< 32) ||| BitVec.ofNat 64 w
  | .usort u => (5#64 <<< 32) ||| BitVec.ofNat 64 u
  | .dt d => (9#64 <<< 32) ||| BitVec.ofNat 64 d
  | _ => 0xFFFFFFFFFFFFFFFF#64

/-- Predicate that a decoded `SmtSort` lies in the extended Pass-1 sort fragment (`Bool`, `Int`,
`Real`, `BV`, `USort`, `DT` with 32-bit parameters). -/
@[expose] public def ExtSortOk : SmtSort → Prop
  | .bool | .int | .real => True
  | .bv w => w < 2 ^ 32
  | .usort u => u < 2 ^ 32
  | .dt d => d < 2 ^ 32
  | _ => False

/-- Pure byte-to-decoded-table match premise for `dtDeclsWfWithTablesB_of_rawDtTableOk`. -/
@[expose] public def DtTablesMatch (in0 : List UInt8) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) : Prop :=
  let ph := (probHdrAt in0).toWire
  sorts.size = ph.nSorts.toNat ∧
  syms.size = ph.nSyms.toNat ∧
  (∀ s (hs : s < sorts.size),
    let sp := rawSortPack in0 in0 ph.nSorts.toNat s
    let sr := sortRecAt in0 (64 + 16 * s)
    ((sp >>> 32) = 4#64 ∧
      ∃ (ha : sr.a.toNat < s) (hb : sr.b.toNat < s),
        sorts[s]'hs = .array (sorts[sr.a.toNat]'(by omega)) (sorts[sr.b.toNat]'(by omega))) ∨
    ((sp >>> 32) ≠ 4#64 ∧
      sp = extSortPack (sorts[s]'hs) ∧ ExtSortOk (sorts[s]'hs))) ∧
  (∀ y (hy : y < syms.size),
    let yr := symRecAt in0 (64 + 16 * (ph.nSorts.toNat + y))
    let (sk, fsig) := syms[y]'hy
    ((yr.kind_arity &&& 0xFF#32) = 2#32 → sk = .ctorSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 3#32 → sk = .selSym) ∧
    fsig.args.length = (yr.kind_arity >>> 8).toNat ∧
    (∃ hrs : yr.ret_sort.toNat < sorts.size, fsig.ret = sorts[yr.ret_sort.toNat]'hrs) ∧
    (∀ j (hj : j < fsig.args.length),
      ∃ has : u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + j) < sorts.size,
        fsig.args[j]'hj =
          sorts[u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + j)]'has))

private theorem bv64_tag_or_hi {t : BitVec 64} {a : Nat} (ht : t.toNat < 2 ^ 32) (ha : a < 2 ^ 32) :
    (((t <<< 32) ||| BitVec.ofNat 64 a) >>> 32) = t := by
  apply BitVec.eq_of_getElem_eq
  intro b hb64
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  by_cases hb : b < 32
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have ha0 : (BitVec.ofNat 64 a).getLsbD (32 + b) = false := by
      rw [BitVec.getLsbD_ofNat]
      have hpow : 2 ^ 32 ≤ 2 ^ (32 + b) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : a < 2 ^ (32 + b))]
    have hlt64 : 32 + b < 64 := by omega
    have hge32 : ¬ (32 + b < 32) := by omega
    have hsub : 32 + b - 32 = b := by omega
    simp only [hlt64, hge32, hsub, ha0, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.or_false]
  · have ht0 : t.getLsbD b = false := by
      rw [BitVec.getLsbD]
      have hpow : 2 ^ 32 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : t.toNat < 2 ^ b)]
    rw [ht0, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]

private theorem bv64_tag_or_lo {t : BitVec 64} {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.setWidth 32 ((t <<< 32) ||| BitVec.ofNat 64 a)).toNat = a := by
  have heq : BitVec.setWidth 32 ((t <<< 32) ||| BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_getElem_eq
    intro b hb
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp [hb, show b < 64 by omega]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

public theorem extSortPack_inj {s1 s2 : SmtSort}
    (h1 : ExtSortOk s1) (h2 : ExtSortOk s2) (heq : extSortPack s1 = extSortPack s2) : s1 = s2 := by
  have hlo (tag : BitVec 64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
      (h : ((tag <<< 32) ||| BitVec.ofNat 64 a) = ((tag <<< 32) ||| BitVec.ofNat 64 b)) : a = b :=
        by
    have h1 := congrArg (fun v : BitVec 64 => (BitVec.setWidth 32 v).toNat) h
    rw [bv64_tag_or_lo ha, bv64_tag_or_lo hb] at h1; exact h1
  cases s1 <;> cases s2 <;> simp only [ExtSortOk] at h1 h2 <;> dsimp only [extSortPack] at heq
  all_goals first
    | rfl | exact False.elim h1 | exact False.elim h2 | exact absurd heq (by decide)
    | exact congrArg _ (hlo _ h1 h2 heq)
    | (exfalso; have hhi := congrArg (fun v : BitVec 64 => v >>> 32) heq;
       try rw [bv64_tag_or_hi (by decide) h1] at hhi
       try rw [bv64_tag_or_hi (by decide) h2] at hhi
       exact absurd hhi (by decide))

private theorem extSortPack_dt_of_hi {s : SmtSort} (hs : ExtSortOk s)
    (hhi : (extSortPack s >>> 32) = 9#64) :
    s = .dt (BitVec.setWidth 32 (extSortPack s)).toNat := by
  cases s <;> simp only [ExtSortOk] at hs <;> dsimp only [extSortPack] at hhi ⊢
  all_goals first
    | exact False.elim hs
    | (try rw [bv64_tag_or_hi (by decide) hs] at hhi
       exact absurd hhi (by decide))
    | (rw [bv64_tag_or_lo hs])

private theorem smtSort_beq_self (s : SmtSort) : (s == s) = true :=
  beq_iff_eq.mpr rfl

private theorem nodup_of_getElem_inj {α : Type} {xs : List α}
    (hinj : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih fun i j hi hj heq => ?_⟩
    · rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
      have h0 := hinj 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) hget.symm
      omega
    · have h0 := hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) heq
      omega

private theorem natListNodupB_of_nodup : ∀ {xs : List Nat}, xs.Nodup → natListNodupB xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    unfold natListNodupB
    simp [h.1, natListNodupB_of_nodup h.2]

private theorem nodup_of_count_eq_one {xs : List Nat}
    (h : ∀ x ∈ xs, xs.count x = 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    have ha : (a :: rest).count a = 1 := h a (List.mem_cons_self ..)
    rw [List.count_cons_self] at ha
    have ha0 : rest.count a = 0 := by omega
    refine ⟨fun hmem => by have := List.count_pos_iff.mpr hmem; omega, ih fun x hx => ?_⟩
    have hx1 : (a :: rest).count x = 1 := h x (List.mem_cons_of_mem a hx)
    have hne : x ≠ a := fun heq => by subst heq; have := List.count_pos_iff.mpr hx; omega
    have hbeq : (a == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
    rw [List.count_cons, hbeq] at hx1; simpa using hx1

private theorem rawDtFindDeclIdx_go_sound {in0 : List UInt8} {wantDtId : Nat}
    {ph : ProbHeader} {i : Nat} {ds : List DtDeclWire} {res : BitVec 64}
    (hgo : rawDtFindDeclIdx.go in0 wantDtId ph i ds = res)
    (hne : res ≠ 0xFFFFFFFFFFFFFFFF#64) (hi : i + ds.length < 2 ^ 64) :
    ∃ (k : Nat) (hk : k < ds.length),
      res = BitVec.ofNat 64 (i + k) ∧
      (ds[k]'hk).sortId.toNat < ph.nSorts.toNat ∧
      let sp := rawSortPack in0 in0 ph.nSorts.toNat (ds[k]'hk).sortId.toNat
      (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = wantDtId := by
  induction ds generalizing i with
  | nil => exact absurd hgo.symm hne
  | cons dw rest ih =>
    rw [rawDtFindDeclIdx_go_cons] at hgo
    by_cases hsid : dw.sortId.toNat < ph.nSorts.toNat
    · simp only [hsid, ↓reduceIte] at hgo
      by_cases hmatch : (rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat >>> 32) = 9#64 ∧
          (BitVec.setWidth 32 (rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat)).toNat =
            wantDtId
      · simp only [hmatch.1, hmatch.2, and_self, ↓reduceIte] at hgo
        exact ⟨0, Nat.zero_lt_succ _, hgo.symm, hsid, hmatch.1, hmatch.2⟩
      · simp only [hmatch, ↓reduceIte] at hgo
        rcases ih hgo (by simp at hi; omega) with ⟨k, hk, hres, hs, htag, hid⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, by rw [hres]; congr 1; omega, hs, htag, hid⟩
    · simp only [hsid, ↓reduceIte] at hgo
      rcases ih hgo (by simp at hi; omega) with ⟨k, hk, hres, hs, htag, hid⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, by rw [hres]; congr 1; omega, hs, htag, hid⟩

private theorem sortInhabitedWith_mono {decls inhab1 inhab2 : List Nat} {s : SmtSort}
    (hsub : ∀ d, inhab1.contains d = true → inhab2.contains d = true)
    (hs : sortInhabitedWith decls inhab1 s = true) :
    sortInhabitedWith decls inhab2 s = true := by
  induction s with
  | array _ _ _ ih => exact ih hs
  | dt d =>
    dsimp only [sortInhabitedWith] at hs ⊢
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, hsub d hs.2⟩
  | _ => exact hs

private theorem validateDtCtorWire_of_rawDtCtorOk {in0 : List UInt8}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {dw : DtDeclWire} {dtId : Nat} {cw : DtCtorWire}
    (hmatch : DtTablesMatch in0 sorts syms)
    (hdwSid : dw.sortId.toNat < sorts.size)
    (hdwSort : sorts[dw.sortId.toNat]'hdwSid = .dt dtId)
    (hcw : RawDtCtorOk in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
      (probHdrAt in0).toWire.nDt.toNat dtId cw) :
    ∃ args : List SmtSort,
      validateDtCtorWire? sorts syms dw.sortId dtId cw = some args ∧
      args.length = cw.selSyms.size ∧
      let yr := symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + cw.ctorSym.toNat))
      ∀ j (hj : j < args.length),
        ∃ has : u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 + yr.arg_pool_off.toNat +
          j) < sorts.size,
          args[j]'hj =
            sorts[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
              yr.arg_pool_off.toNat + j)]'has := by
  rcases hmatch with ⟨hssz, hysz, hsM, hyM⟩
  rcases hcw with ⟨hcsLt, _, hck, hcar, hcretSp, hsels⟩
  have hcsLt' : cw.ctorSym.toNat < syms.size := by omega
  have hy := hyM cw.ctorSym.toNat hcsLt'
  dsimp only at hy
  rcases hcsPair : syms[cw.ctorSym.toNat]'hcsLt' with ⟨kind, fsig⟩
  rw [hcsPair] at hy
  rcases hy with ⟨hctorK, _, hargsLen, ⟨hretLt, hretEq⟩, hargsAt⟩
  have hkindEq : kind = .ctorSym := hctorK hck
  have hnonArr : ∀ s (hs : s < sorts.size),
      (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64 →
      rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s = extSortPack (sorts[s]'hs) ∧
        ExtSortOk (sorts[s]'hs) := fun s hs hne => by
    rcases hsM s hs with ⟨h4, _⟩ | ⟨_, h1, h2⟩
    · exact absurd h4 hne
    · exact ⟨h1, h2⟩
  have hdtIdLt : dtId < 2 ^ 32 := by
    have hok := (hsM dw.sortId.toNat hdwSid)
    rcases hok with ⟨_, _, _, harr⟩ | ⟨_, _, h2⟩
    · rw [hdwSort] at harr; cases harr
    · rw [hdwSort] at h2; exact h2
  have hdtSpHi : (((9#64 <<< 32) ||| BitVec.ofNat 64 dtId) >>> 32) = 9#64 :=
    bv64_tag_or_hi (by decide) hdtIdLt
  have hretDt : fsig.ret = .dt dtId := by
    rcases hnonArr _ hretLt (by rw [hcretSp, hdtSpHi]; decide) with ⟨h1, h2⟩
    rw [hcretSp] at h1
    rw [hretEq]; exact extSortPack_inj h2 hdtIdLt h1.symm
  have hlenEq : fsig.args.length = cw.selSyms.size := hargsLen.trans hcar
  have hcheckSels : ∀ (k : Nat) (hk : k ≤ cw.selSyms.size),
      validateDtCtorWire?.checkSels syms dtId (cw.selSyms.toList.drop k) (fsig.args.drop k) =
        true := by
    intro k hk
    induction hrem : cw.selSyms.size - k generalizing k with
    | zero =>
      have h1 : cw.selSyms.toList.drop k = [] := by rw [List.drop_eq_nil_iff]; simp; omega
      have h2 : fsig.args.drop k = [] := by rw [List.drop_eq_nil_iff]; omega
      rw [h1, h2]; rfl
    | succ r ih =>
      have hkLt : k < cw.selSyms.size := by omega
      have hkLtA : k < fsig.args.length := by omega
      rw [List.drop_eq_getElem_cons (by simpa using hkLt), List.drop_eq_getElem_cons hkLtA]
      dsimp only [validateDtCtorWire?.checkSels]
      rcases hsels k hkLt with ⟨hssLt, _, hsk, hsar, hsargSp, hsretSp⟩
      have hssLt' : (cw.selSyms[k]'hkLt).toNat < syms.size := by omega
      have hys := hyM _ hssLt'
      dsimp only at hys
      rcases hselPair : syms[(cw.selSyms[k]'hkLt).toNat]'hssLt' with ⟨selKind, selSig⟩
      rw [hselPair] at hys
      rcases hys with ⟨_, hselK, hsargsLen, ⟨hsretLt, hsretEq⟩, hsargsAt⟩
      have hsKindEq : selKind = .selSym := hselK hsk
      have hsLen1 : selSig.args.length = 1 := hsargsLen.trans hsar
      rcases hsargsAt 0 (by omega) with ⟨hsargLt, hsargEq⟩
      have hsargDt : selSig.args[0]'(by omega) = .dt dtId := by
        simp only [Nat.add_zero] at hsargSp hsargEq hsargLt
        rcases hnonArr _ hsargLt (by rw [hsargSp, hdtSpHi]; decide) with ⟨h1, h2⟩
        rw [hsargSp] at h1; rw [hsargEq]; exact extSortPack_inj h2 hdtIdLt h1.symm
      have hsargsList : selSig.args = [.dt dtId] := by
        cases hxs : selSig.args with
        | nil => rw [hxs] at hsLen1; cases hsLen1
        | cons a rest =>
          cases rest with
          | nil =>
            have h0 : selSig.args[0]'(by omega) = a := by simp [hxs]
            rw [← h0, hsargDt]
          | cons _ _ => rw [hxs] at hsLen1; simp at hsLen1
      rcases hargsAt k hkLtA with ⟨hcaLt, hcaEq⟩
      have hsretEqArg : selSig.ret = fsig.args[k]'hkLtA := by
        rw [hsretEq, hcaEq]
        by_cases h4 :
            (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
              (symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
                (cw.selSyms[k]'hkLt).toNat))).ret_sort.toNat >>> 32) = 4#64
        · have hsidEq := hsretSp.2 h4
          simp only [hsidEq]
        · rcases hnonArr _ hsretLt h4 with ⟨h1, h2⟩
          rcases hnonArr _ hcaLt (by rwa [← hsretSp.1]) with ⟨h3, h4'⟩
          rw [hsretSp.1, h3] at h1
          exact extSortPack_inj h2 h4' h1.symm
      have hgetSel : syms[(cw.selSyms.toList[k]'(by simpa using hkLt)).toNat]? =
          some (selKind, selSig) := by
        have hidxEq : (cw.selSyms.toList[k]'(by simpa using hkLt)).toNat =
          (cw.selSyms[k]'hkLt).toNat := rfl
        rw [hidxEq, Array.getElem?_eq_getElem hssLt']; exact congrArg some hselPair
      rw [hgetSel]; dsimp only
      have htail := ih (k + 1) (by omega) (by omega)
      have hb1 : (selKind == .selSym) = true := by rw [hsKindEq]; rfl
      have hb2 : (selSig.args == [.dt dtId]) = true := by
        rw [hsargsList]; change ((SmtSort.dt dtId == SmtSort.dt dtId) && true) = true
        rw [smtSort_beq_self]; rfl
      have hb3 : (selSig.ret == fsig.args[k]'hkLtA) = true := by
        rw [hsretEqArg]; exact smtSort_beq_self _
      rw [hb1, hb2, hb3, htail]; rfl
  refine ⟨fsig.args, ?_, hlenEq, hargsAt⟩
  dsimp only [validateDtCtorWire?]
  rw [Array.getElem?_eq_getElem hcsLt', hcsPair, Array.getElem?_eq_getElem hdwSid, hdwSort]
  dsimp only [bind, Option.bind]
  have hchk0 := hcheckSels 0 (Nat.zero_le _)
  simp only [List.drop_zero] at hchk0
  have hb1 : (kind != .ctorSym) = false := by rw [hkindEq]; rfl
  have hb2 : (SmtSort.dt dtId != SmtSort.dt dtId) = false := by
    change (!(SmtSort.dt dtId == SmtSort.dt dtId)) = false; rw [smtSort_beq_self]; rfl
  have hb3 : (fsig.ret != SmtSort.dt dtId) = false := by rw [hretDt]; exact hb2
  have hb4 : (fsig.args.length != cw.selSyms.size) = false := by rw [hlenEq]; simp
  rw [hb1, hb2, hb3, hb4]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hchk0]

private theorem extractValidatedDtWires_of_rawDt {in0 : List UInt8}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {dts : Array DtDeclWire}
    (hmatch : DtTablesMatch in0 sorts syms)
    (hallDecls : ∀ i (hi : i < dts.size),
      let dw := dts[i]'hi
      0 < dw.ctors.size ∧
      dw.sortId.toNat < (probHdrAt in0).toWire.nSorts.toNat ∧
      let sp := rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat dw.sortId.toNat
      (sp >>> 32) = 9#64 ∧
      let dtId := (BitVec.setWidth 32 sp).toNat
      rawDtFindDeclIdx in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
        (probHdrAt in0).toWire.nDt.toNat dtId = BitVec.ofNat 64 i ∧
      ∀ cw ∈ dw.ctors.toList, RawDtCtorOk in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
        (probHdrAt in0).toWire.nDt.toNat dtId cw) :
    ∃ specs : List (Nat × List (List SmtSort)),
      extractValidatedDtWires? sorts syms dts.toList = some specs ∧
      ∃ hlen : specs.length = dts.size,
      (∀ i (hi : i < dts.size),
        (specs[i]'(by omega)).1 = (BitVec.setWidth 32 (rawSortPack in0 in0
          (probHdrAt in0).toWire.nSorts.toNat (dts[i]'hi).sortId.toNat)).toNat ∧
        ∃ hclen : (specs[i]'(by omega)).2.length = (dts[i]'hi).ctors.size,
        ∀ c (hc : c < (dts[i]'hi).ctors.size),
          let cw := (dts[i]'hi).ctors[c]'hc
          let yr := symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
            cw.ctorSym.toNat))
          let args := (specs[i]'(by omega)).2[c]'(by omega)
          args.length = cw.selSyms.size ∧
          ∀ a (ha : a < args.length),
            ∃ has : u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
              yr.arg_pool_off.toNat + a) < sorts.size,
              args[a]'ha =
                sorts[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
                  yr.arg_pool_off.toNat + a)]'has) := by
  have hssz := hmatch.1; have hsM := hmatch.2.2.1
  let declDtId (i : Nat) (hi : i < dts.size) : Nat :=
    (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
      (dts[i]'hi).sortId.toNat)).toNat
  have hdeclSort : ∀ i (hi : i < dts.size),
      ∃ hsid : (dts[i]'hi).sortId.toNat < sorts.size,
        sorts[(dts[i]'hi).sortId.toNat]'hsid = .dt (declDtId i hi) := by
    intro i hi
    rcases hallDecls i hi with ⟨_, hsid, htag, _, _⟩
    have hsid' : (dts[i]'hi).sortId.toNat < sorts.size := by omega
    refine ⟨hsid', ?_⟩
    have hm : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat (dts[i]'hi).sortId.toNat =
        extSortPack (sorts[(dts[i]'hi).sortId.toNat]'hsid') ∧
        ExtSortOk (sorts[(dts[i]'hi).sortId.toNat]'hsid') := by
      rcases hsM _ hsid' with ⟨h4, _⟩ | ⟨_, h1, h2⟩
      · rw [htag] at h4; exact absurd h4 (by decide)
      · exact ⟨h1, h2⟩
    have hhi : (extSortPack (sorts[(dts[i]'hi).sortId.toNat]'hsid') >>> 32) = 9#64 := by
      rw [← hm.1]; exact htag
    have hdt := extSortPack_dt_of_hi hm.2 hhi
    rwa [← hm.1] at hdt
  have hextract : ∀ (rem : Nat) (hrem : rem ≤ dts.size),
      let k := dts.size - rem
      ∃ specs : List (Nat × List (List SmtSort)),
        extractValidatedDtWires? sorts syms (dts.toList.drop k) = some specs ∧
        ∃ hlen : specs.length = rem,
        (∀ j (hj : j < rem),
          (specs[j]'(by omega)).1 = declDtId (k + j) (by omega) ∧
          ∃ hclen : (specs[j]'(by omega)).2.length = (dts[k + j]'(by omega)).ctors.size,
          ∀ c (hc : c < (dts[k + j]'(by omega)).ctors.size),
            let cw := (dts[k + j]'(by omega)).ctors[c]'hc
            let yr := symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
              cw.ctorSym.toNat))
            let args := (specs[j]'(by omega)).2[c]'(by omega)
            args.length = cw.selSyms.size ∧
            ∀ a (ha : a < args.length),
              ∃ has : u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
                yr.arg_pool_off.toNat + a) < sorts.size,
                args[a]'ha =
                  sorts[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
                    yr.arg_pool_off.toNat + a)]'has) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have hnil : dts.toList.drop (dts.size - 0) = [] := by rw [List.drop_eq_nil_iff]; simp
      dsimp only; rw [hnil]; exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hrem
      dsimp only
      let k := dts.size - (r + 1)
      have hkLt : k < dts.size := by dsimp only [k]; omega
      have hkNext : dts.size - r = k + 1 := by dsimp only [k]; omega
      have hdrop : dts.toList.drop (dts.size - (r + 1)) =
          (dts[k]'hkLt) :: dts.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simpa using hkLt)
      rw [hdrop]
      let dw := dts[k]'hkLt
      rcases hallDecls k hkLt with ⟨hposC, hsid, htag, hfind, hctorsOk⟩
      rcases hdeclSort k hkLt with ⟨hsid', hsortEq⟩
      have hmapC : ∀ (rc : Nat) (hrc : rc ≤ dw.ctors.size),
          let c := dw.ctors.size - rc
          ∃ argLists : List (List SmtSort),
            (dw.ctors.toList.drop c).mapM (validateDtCtorWire? sorts syms dw.sortId (declDtId k
              hkLt)) =
              some argLists ∧
            ∃ hlen : argLists.length = rc,
            ∀ j (hj : j < rc),
              let cw := dw.ctors[c + j]'(by omega)
              let yr := symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
                cw.ctorSym.toNat))
              (argLists[j]'(by omega)).length = cw.selSyms.size ∧
              ∀ a (ha : a < (argLists[j]'(by omega)).length),
                ∃ has : u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
                  yr.arg_pool_off.toNat + a) < sorts.size,
                  (argLists[j]'(by omega))[a]'ha =
                    sorts[u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
                      yr.arg_pool_off.toNat + a)]'has := by
        intro rc
        induction rc with
        | zero =>
          intro _
          have hnil : dw.ctors.toList.drop (dw.ctors.size - 0) = [] :=
            by rw [List.drop_eq_nil_iff]; simp
          dsimp only; rw [hnil]; exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        | succ rc' ihc =>
          intro hrc
          dsimp only
          let c := dw.ctors.size - (rc' + 1)
          have hcLt : c < dw.ctors.size := by dsimp only [c]; omega
          have hcNext : dw.ctors.size - rc' = c + 1 := by dsimp only [c]; omega
          have hdropC : dw.ctors.toList.drop (dw.ctors.size - (rc' + 1)) =
              (dw.ctors[c]'hcLt) :: dw.ctors.toList.drop (c + 1) :=
            List.drop_eq_getElem_cons (by simpa using hcLt)
          rw [hdropC, List.mapM_cons]
          have hcw1 := validateDtCtorWire_of_rawDtCtorOk hmatch hsid' hsortEq
            (hctorsOk (dw.ctors[c]'hcLt) (Array.mem_toList_iff.mpr (Array.getElem_mem hcLt)))
          rcases hcw1 with ⟨args, hval, hargsLen, hargsAt⟩
          rcases ihc (by omega) with ⟨restA, hmapRest, hrestLen, hrestAt⟩
          dsimp only at hmapRest hrestLen hrestAt
          have hmapRest' : (dw.ctors.toList.drop (c + 1)).mapM
              (validateDtCtorWire? sorts syms dw.sortId (declDtId k hkLt)) = some restA := by
            simpa [hcNext] using hmapRest
          refine ⟨args :: restA, by
            dsimp only [dw] at hval hmapRest' ⊢
            rw [hval, hmapRest']; rfl, by simp [hrestLen], fun j hj => ?_⟩
          cases j with
          | zero => simpa using ⟨hargsLen, hargsAt⟩
          | succ j' =>
            have h1 := hrestAt j' (by omega)
            have hidx : dw.ctors.size - rc' + j' = c + (j' + 1) := by omega
            simpa [hidx] using h1
      rcases hmapC dw.ctors.size (Nat.le_refl _) with ⟨ctorArgLists, hmapAll, hcalLen, hcalAt⟩
      dsimp only at hmapAll hcalLen hcalAt
      simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at hmapAll hcalAt
      rcases ih (by omega) with ⟨tailSpecs, htailDec, htailLen, htailAt⟩
      dsimp only at htailDec htailLen htailAt
      have htailDec' : extractValidatedDtWires? sorts syms (dts.toList.drop (k + 1)) =
        some tailSpecs := by
        simpa [hkNext] using htailDec
      have hneEmpty : (dts[k]'hkLt).ctors.isEmpty = false := by
        simp [Array.isEmpty, show (dts[k]'hkLt).ctors.size ≠ 0 by omega]
      refine ⟨(declDtId k hkLt, ctorArgLists) :: tailSpecs, ?_, by simp [htailLen], fun j hj => ?_⟩
      · dsimp only [extractValidatedDtWires?]
        rw [ite_eq_right (by rw [hneEmpty]; decide), Array.getElem?_eq_getElem hsid', hsortEq]
        dsimp only [bind, Bind.bind, Option.bind]
        rw [hmapAll]; dsimp only [bind, Bind.bind, Option.bind]
        rw [htailDec']
      · cases j with
        | zero =>
          refine ⟨rfl, by simpa using hcalLen, fun c hc => ?_⟩
          have h1 := hcalAt c (by omega)
          simpa using h1
        | succ j' =>
          have h1 := htailAt j' (by omega)
          have hidx : dts.size - r + j' = k + (j' + 1) := by omega
          simpa [hidx] using h1
  rcases hextract dts.size (Nat.le_refl _) with ⟨specs, hspecsDec, hspecsLen, hspecsAt⟩
  dsimp only at hspecsDec hspecsLen hspecsAt
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at hspecsDec hspecsAt
  exact ⟨specs, hspecsDec, hspecsLen, hspecsAt⟩

/-- Pure soundness bridge: `RawDtTableOk in0` + `DtTablesMatch in0 sorts syms` implies
`Wire.dtDeclsWfWithTablesB sorts syms (rawDtWords ...) = true` (SMT-LIB 2.6 §4.2.3, `S4-04`). -/
public theorem dtDeclsWfWithTablesB_of_rawDtTableOk {in0 : List UInt8}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    (hmatch : DtTablesMatch in0 sorts syms)
    (hdtOk : RawDtTableOk in0) :
    dtDeclsWfWithTablesB sorts syms
      (rawDtWords in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
        (probHdrAt in0).toWire.nDt.toNat) = true := by
  rcases hdtOk with ⟨dts, hdec, hdtsLe64, hallSorts, hallDecls, masks, hmask0, hmasksStep,
    hmasksEnd⟩
  have hssz := hmatch.1; have hsM := hmatch.2.2.1
  let dtWordOff := (probHdrAt in0).toWire.layout.dtOff / 4
  let nDt := (probHdrAt in0).toWire.nDt.toNat
  let declDtId (i : Nat) (hi : i < dts.size) : Nat :=
    (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
      (dts[i]'hi).sortId.toNat)).toNat
  rcases extractValidatedDtWires_of_rawDt hmatch hallDecls with ⟨specs, hspecsDec, hspecsLen,
    hspecsAt⟩
  dsimp only [dtDeclsWfWithTablesB]
  rw [hdec]
  dsimp only
  rw [hspecsDec]
  dsimp only
  let declaredDts := specs.map Prod.fst
  have hdeclLen : declaredDts.length = dts.size := by simp [declaredDts, hspecsLen]
  have hdeclGet : ∀ i (hi : i < dts.size), declaredDts[i]'(by omega) = declDtId i hi :=
    fun i hi => by
    simp only [declaredDts, List.getElem_map]
    exact (hspecsAt i (by omega)).1
  -- (1) `allDtSortsDeclared = true`
  have hallDtDeclared :
      (sorts.toList.all fun s =>
        match s with
        | .dt d => declaredDts.contains d
        | _ => true) = true := by
    rw [List.all_eq_true]
    intro s hsMem
    rcases List.getElem_of_mem hsMem with ⟨idx, hidx, rfl⟩
    have hidx' : idx < sorts.size := by simpa using hidx
    have hgetL : sorts.toList[idx]'hidx = sorts[idx]'hidx' := rfl
    rw [hgetL]
    cases hst : sorts[idx]'hidx' with
    | dt d =>
      have hm : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat idx =
          extSortPack (SmtSort.dt d) ∧ ExtSortOk (SmtSort.dt d) := by
        rcases hsM idx hidx' with ⟨_, _, _, harr⟩ | ⟨_, h1, h2⟩
        · rw [hst] at harr; cases harr
        · rw [hst] at h1 h2; exact ⟨h1, h2⟩
      have hspHi : (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat idx >>> 32) = 9#64 := by
        rw [hm.1]; exact bv64_tag_or_hi (by decide) hm.2
      have hspLo : (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
        idx)).toNat = d := by
        rw [hm.1]; exact bv64_tag_or_lo hm.2
      have hne := hallSorts idx (by omega) hspHi
      rw [hspLo, rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec] at hne
      rcases rawDtFindDeclIdx_go_sound rfl hne (by simp; omega) with ⟨k, hk, _, _, _, hkd⟩
      have hk' : k < dts.size := by simpa using hk
      have hmem : d ∈ declaredDts := by
        have hget : declaredDts[k]'(by omega) = d := by rw [hdeclGet k hk']; exact hkd
        rw [← hget]; exact List.getElem_mem (by omega)
      exact List.contains_iff_mem.mpr hmem
    | _ => rfl
  -- (2) `natListNodupB declaredDts = true`
  have hdeclNodup : natListNodupB declaredDts = true := by
    apply natListNodupB_of_nodup
    apply nodup_of_getElem_inj
    intro i j hi hj heq
    have hi' : i < dts.size := by omega
    have hj' : j < dts.size := by omega
    rw [hdeclGet i hi', hdeclGet j hj'] at heq
    have hfi := (hallDecls i hi').2.2.2.1
    have hfj := (hallDecls j hj').2.2.2.1
    change rawDtFindDeclIdx in0 dtWordOff nDt (declDtId i hi') = BitVec.ofNat 64 i at hfi
    change rawDtFindDeclIdx in0 dtWordOff nDt (declDtId j hj') = BitVec.ofNat 64 j at hfj
    rw [heq] at hfi
    have hbv : BitVec.ofNat 64 i = BitVec.ofNat 64 j := hfi.symm.trans hfj
    have hn := congrArg BitVec.toNat hbv
    rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)] at hn; exact hn
  -- (3) `natListNodupB (allCtorSyms ++ allSelSyms) = true`
  have hsymsNodup : natListNodupB
      ((dts.toList.flatMap fun dw => dw.ctors.toList.map fun cw => cw.ctorSym.toNat) ++
       (dts.toList.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
         cw.selSyms.toList.map UInt32.toNat)) = true := by
    let allFlat := dts.toList.flatMap fun dw =>
      dw.ctors.toList.flatMap fun cw => cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat
    have hcountEq : ∀ x,
      ((dts.toList.flatMap fun dw => dw.ctors.toList.map fun cw => cw.ctorSym.toNat) ++
        (dts.toList.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
          cw.selSyms.toList.map UInt32.toNat)).count x =
        allFlat.count x := by
      intro x
      rw [List.count_append]
      dsimp only [allFlat]
      induction dts.toList with
      | nil => simp
      | cons dw dr ih =>
        simp only [List.flatMap_cons, List.count_append]
        have hdw : (dw.ctors.toList.map fun cw => cw.ctorSym.toNat).count x +
            (dw.ctors.toList.flatMap fun cw => cw.selSyms.toList.map UInt32.toNat).count x =
            (dw.ctors.toList.flatMap fun cw =>
              cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count x := by
          induction dw.ctors.toList with
          | nil => simp
          | cons cw cr ihc =>
            simp only [List.map_cons, List.flatMap_cons, List.count_cons, List.count_append]; omega
        omega
    apply natListNodupB_of_nodup
    apply nodup_of_count_eq_one
    intro x hx
    rw [hcountEq x]
    have hmemFlat : x ∈ allFlat := by
      have hpos : 0 < allFlat.count x := by
        rw [← hcountEq x]; exact List.count_pos_iff.mpr hx
      exact List.count_pos_iff.mp hpos
    rw [← rawDtSymUses_eq_count in0 dtWordOff nDt x dts hdec]
    dsimp only [allFlat] at hmemFlat
    rw [List.mem_flatMap] at hmemFlat
    rcases hmemFlat with ⟨dw, hdwMem, hcwMem⟩
    rcases List.getElem_of_mem hdwMem with ⟨di, hdi, rfl⟩
    have hdi' : di < dts.size := by simpa using hdi
    rw [List.mem_flatMap] at hcwMem
    rcases hcwMem with ⟨cw, hcwIn, hxIn⟩
    have hcwOk := (hallDecls di hdi').2.2.2.2 cw hcwIn
    simp only [List.mem_cons, List.mem_map] at hxIn
    rcases hxIn with rfl | ⟨sel, hselMem, rfl⟩
    · exact hcwOk.2.1
    · rcases List.getElem_of_mem hselMem with ⟨sj, hsj, rfl⟩
      exact (hcwOk.2.2.2.2.2 sj (by simpa using hsj)).2.1
  -- (4) `declaredDts.all (computeInhabitedDtIds declaredDts specs specs.length []).contains = true`
  have hallInhab : declaredDts.all (computeInhabitedDtIds declaredDts specs specs.length
    []).contains = true := by
    have hstepInhab : ∀ (r : Nat) (inhab : List Nat), r < dts.size →
        (∀ i (hi : i < dts.size), ((masks r >>> i) &&& 1#64) = 1#64 →
          inhab.contains (declDtId i hi) = true) →
        ∀ i (hi : i < dts.size),
          (∃ cw ∈ (dts[i]'hi).ctors.toList,
            RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r)) →
          (specs[i]'(by omega)).2.any (fun args =>
            args.all (sortInhabitedWith declaredDts inhab)) = true := by
      intro r inhab hr hcov i hi ⟨cw, hcwMem, hcwInhab⟩
      rcases List.getElem_of_mem hcwMem with ⟨ci, hci, rfl⟩
      have hci' : ci < (dts[i]'hi).ctors.size := by simpa using hci
      have hspI := hspecsAt i (by omega)
      rcases hspI with ⟨_, hspIlen, hspIctors⟩
      have hargsInfo := hspIctors ci hci'
      have hcwOk := (hallDecls i hi).2.2.2.2 ((dts[i]'hi).ctors[ci]'hci')
        (Array.mem_toList_iff.mpr (Array.getElem_mem hci'))
      rw [List.any_eq_true]
      refine ⟨(specs[i]'(by omega)).2[ci]'(by omega), List.getElem_mem (by omega), ?_⟩
      rw [List.all_eq_true]
      intro argS hargMem
      rcases List.getElem_of_mem hargMem with ⟨aj, haj, rfl⟩
      rcases hargsInfo.2 aj haj with ⟨has, hargEq⟩
      let argSid := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
        (symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          ((dts[i]'hi).ctors[ci]'hci').ctorSym.toNat))).arg_pool_off.toNat + aj)
      have has' : argSid < sorts.size := has
      have hargEq' : ((specs[i]'(by omega)).2[ci]'(by omega))[aj]'haj = sorts[argSid]'has' := hargEq
      suffices hS : sortInhabitedWith declaredDts inhab (sorts[argSid]'has') = true by
        simpa [hargEq'] using hS
      have hajLtAr : aj < ((symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          ((dts[i]'hi).ctors[ci]'hci').ctorSym.toNat))).kind_arity >>> 8).toNat := by
        have := hcwOk.2.2.2.1; have := hargsInfo.1; omega
      rcases hcwInhab aj hajLtAr with ⟨leafSid, hunw, hleafOk⟩
      have hrecInhab : ∀ (sid : Nat) (hsid : sid < sorts.size),
          rawUnwrapArraySort in0 (probHdrAt in0).toWire.nSorts.toNat sid = some leafSid →
          sortInhabitedWith declaredDts inhab (sorts[sid]'hsid) = true := by
        intro sid
        induction sid using Nat.strongRecOn with
        | ind sid ihS =>
          intro hsid hunwS
          rcases hsM sid hsid with ⟨h4, _, hb, harrEq⟩ | ⟨hne4, h1, h2⟩
          · rw [harrEq]; dsimp only [sortInhabitedWith]
            unfold rawUnwrapArraySort at hunwS
            simp only [h4, ↓reduceIte, hb, ↓reduceDIte] at hunwS
            exact ihS _ hb (by omega) hunwS
          · unfold rawUnwrapArraySort at hunwS
            simp only [hne4, ↓reduceIte, Option.some.injEq] at hunwS
            subst hunwS
            cases hst : sorts[sid]'hsid with
            | dt d =>
              rw [hst] at h1 h2
              have hspHi : (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat sid >>> 32) =
                  9#64 := by
                rw [h1]; exact bv64_tag_or_hi (by decide) h2
              have hspLo : (BitVec.setWidth 32 (rawSortPack in0 in0
                  (probHdrAt in0).toWire.nSorts.toNat sid)).toNat = d := by
                rw [h1]; exact bv64_tag_or_lo h2
              have hciIn := hleafOk hspHi
              have hciIn' : (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat < 64 ∧
                  ((masks r >>> (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat) &&& 1#64) = 1#64 := by
                dsimp only at hciIn; rwa [hspLo] at hciIn
              have hneBad : rawDtFindDeclIdx in0 dtWordOff nDt d ≠ 0xFFFFFFFFFFFFFFFF#64 := by
                intro hbad; rw [hbad] at hciIn'; exact absurd hciIn'.1 (by decide)
              rw [rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec] at hneBad
              rcases rawDtFindDeclIdx_go_sound rfl hneBad (by simp; omega) with
                ⟨dk, hdk, hidxEq, _, _, hdkd⟩
              have hdk' : dk < dts.size := by simpa using hdk
              have hidxNat : (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat = dk := by
                rw [rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec, hidxEq,
                  bv64_ofNat_toNat_of_lt (by omega), Nat.zero_add]
              rw [hidxNat] at hciIn'
              have hinInhab : inhab.contains d = true := by
                have hc1 := hcov dk hdk' hciIn'.2
                rwa [show declDtId dk hdk' = d from hdkd] at hc1
              have hmemDecl : d ∈ declaredDts := by
                have hget : declaredDts[dk]'(by omega) = d := by rw [hdeclGet dk hdk']; exact hdkd
                rw [← hget]; exact List.getElem_mem (by omega)
              dsimp only [sortInhabitedWith]
              rw [List.contains_iff_mem.mpr hmemDecl, hinInhab]; rfl
            | array _ _ => rw [hst] at h2; exact absurd h2 (by simp [ExtSortOk])
            | _ => rfl
      exact hrecInhab argSid has' hunw
    have hfix : ∀ (k r : Nat) (inhab : List Nat), r + k = dts.size →
        (∀ i (hi : i < dts.size), ((masks r >>> i) &&& 1#64) = 1#64 →
          inhab.contains (declDtId i hi) = true) →
        ∀ i (hi : i < dts.size), ((masks (r + k) >>> i) &&& 1#64) = 1#64 →
          (computeInhabitedDtIds declaredDts specs k inhab).contains (declDtId i hi) = true := by
      intro k
      induction k with
      | zero => intro r inhab _ hcov i hi hm; exact hcov i hi hm
      | succ k' ih =>
        intro r inhab hrk hcov
        dsimp only [computeInhabitedDtIds]
        let newly := specs.filterMap fun (dtId, ctorArgLists) =>
          if inhab.contains dtId then none
          else if ctorArgLists.any (fun args => args.all (sortInhabitedWith declaredDts inhab)) then
            some dtId
          else none
        change ∀ i (hi : i < dts.size), ((masks (r + (k' + 1)) >>> i) &&& 1#64) = 1#64 →
          (if newly.isEmpty =
            true then inhab else computeInhabitedDtIds declaredDts specs k' (inhab ++
              newly)).contains
            (declDtId i hi) = true
        by_cases hemp : newly.isEmpty = true
        · simp only [hemp, ↓reduceIte]
          have hstay : ∀ t (ht : r + t ≤ dts.size), ∀ i (hi : i < dts.size),
              ((masks (r + t) >>> i) &&& 1#64) = 1#64 → inhab.contains (declDtId i hi) = true := by
            intro t
            induction t with
            | zero => intro _ i hi hm; exact hcov i hi hm
            | succ t' iht =>
              intro ht i hi hm
              rcases hmasksStep (r + t') (by omega) i hi hm with hprev | hnew
              · exact iht (by omega) i hi hprev
              · by_cases hmem : inhab.contains (declDtId i hi) = true
                · exact hmem
                · exfalso
                  have hany := hstepInhab (r + t') inhab (by omega) (iht (by omega)) i hi hnew
                  have hspMem : specs[i]'(by omega) ∈ specs := List.getElem_mem (by omega)
                  have hfst : (specs[i]'(by omega)).1 = declDtId i hi := (hspecsAt i (by omega)).1
                  have hnotC : inhab.contains (declDtId i hi) = false := Bool.eq_false_iff.mpr hmem
                  have hinNew : declDtId i hi ∈ newly := by
                    dsimp only [newly]; rw [List.mem_filterMap]
                    rcases hspi : specs[i]'(by omega) with ⟨dtId, ctorArgLists⟩
                    rw [hspi] at hfst hany hspMem
                    dsimp only at hfst hany
                    refine ⟨(dtId, ctorArgLists), hspMem, ?_⟩
                    dsimp only
                    rw [hfst, hnotC, hany]; rfl
                  have hnil : newly = [] := List.isEmpty_iff.mp hemp
                  rw [hnil] at hinNew; cases hinNew
          exact hstay (k' + 1) (by omega)
        · simp only [hemp]
          have hcovNext : ∀ i (hi : i < dts.size), ((masks (r + 1) >>> i) &&& 1#64) = 1#64 →
              (inhab ++ newly).contains (declDtId i hi) = true := by
            intro i hi hm
            rcases hmasksStep r (by omega) i hi hm with hprev | hnew
            · rw [List.contains_iff_mem, List.mem_append]
              exact Or.inl (List.contains_iff_mem.mp (hcov i hi hprev))
            · by_cases hmem : inhab.contains (declDtId i hi) = true
              · rw [List.contains_iff_mem, List.mem_append]
                exact Or.inl (List.contains_iff_mem.mp hmem)
              · rw [List.contains_iff_mem, List.mem_append]; right
                have hany := hstepInhab r inhab (by omega) hcov i hi hnew
                have hspMem : specs[i]'(by omega) ∈ specs := List.getElem_mem (by omega)
                have hfst : (specs[i]'(by omega)).1 = declDtId i hi := (hspecsAt i (by omega)).1
                have hnotC : inhab.contains (declDtId i hi) = false := Bool.eq_false_iff.mpr hmem
                dsimp only [newly]; rw [List.mem_filterMap]
                rcases hspi : specs[i]'(by omega) with ⟨dtId, ctorArgLists⟩
                rw [hspi] at hfst hany hspMem
                dsimp only at hfst hany
                refine ⟨(dtId, ctorArgLists), hspMem, ?_⟩
                dsimp only
                rw [hfst, hnotC, hany]; rfl
          intro i hi hm
          have h1 := ih (r + 1) (inhab ++ newly) (by omega) hcovNext i hi (by rwa [Nat.add_assoc,
            Nat.add_comm 1 k'])
          exact h1
    rw [List.all_eq_true]
    intro d hdMem
    rcases List.getElem_of_mem hdMem with ⟨i, hi, rfl⟩
    have hi' : i < dts.size := by omega
    rw [hdeclGet i hi', hspecsLen]
    refine hfix dts.size 0 [] (Nat.zero_add _) (fun j hj hm => ?_) i hi'
      (by simpa using hmasksEnd i hi')
    rw [hmask0] at hm; simp at hm
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hallDtDeclared, hdeclNodup⟩, hsymsNodup⟩, hallInhab⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
