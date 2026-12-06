/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base
public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared Memory & Arithmetic Helpers for `Runtime.Proofs.Ffi` (`Runtime.Proofs.Ffi.Basic`)

Scoped `@[c0_load]`/`@[c0_store]` rules and shared framing/alignment lemmas used across the
15 per-function `Runtime.Proofs.Ffi.<c_fn>` leaves. Zero legacy `LcnfC0*Proof/Spec` imports,
zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 1. Scoped `@[c0_load]` / `@[c0_store]` Accessors -/

@[scoped c0_load] public theorem ffi_load_rt_cur {rt : BitVec 64} {st : RtC0State}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    loadVal m i64 (rt + 33552) = some st.hdr.s_cur :=
  LcnfC0Rt.load_s_cur (rtC0Inv_hdr_focus1 hm)

@[scoped c0_load] public theorem ffi_load_rt_end {rt : BitVec 64} {st : RtC0State}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (rtC0Inv rt st ⋆ R) m) :
    loadVal m i64 (rt + 33560) = some st.hdr.s_end :=
  LcnfC0Rt.load_s_end (rtC0Inv_hdr_focus1 hm)

@[scoped c0_load] public theorem ffi_load_ba_len {baObj : LcnfObj} (hc : BaCanon baObj)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem baObj ⋆ R) m) :
    loadVal m i64 (baObj.addr + 8) = some (BitVec.ofNat 64 baObj.scalarData.length) := by
  rw [lcnfObjMem_sarray_eq hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1] at hm
  have hm1 : m =*> cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.scalarData.length) := by
    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
  exact loadVal_cell64 hm1.choose_spec

@[scoped c0_load] public theorem ffi_load_scratch {rt scr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 (rt + 33672#64) scr ⋆ R) m) :
    loadVal m i64 (rt + 33672) = some scr :=
  loadVal_cell64 hm

@[scoped c0_load] public theorem ffi_load_scratch_cap {rt cap : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (cell64 (rt + 33680#64) cap ⋆ R) m) :
    loadVal m i64 (rt + 33680) = some cap :=
  loadVal_cell64 hm

@[scoped c0_store] public theorem ffi_store_array64_zero {a : BitVec 64} {xs : List (BitVec 64)}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a xs ⋆ R) m)
    (h0 : 0 < xs.length) :
    storeOk m i64 a ∧ (array64 a (xs.set 0 v) ⋆ R) (storeMem m i64 a v) := by
  simpa using store_array64 (i := 0) v h0 hm

@[scoped c0_load] public theorem ffi_load_array64_sub1_mul8 {a n : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 a xs ⋆ R) m)
    (hpos : 0 < n.toNat) (hle : n.toNat ≤ xs.length) :
    loadVal m i64 (a + (n - 1) * 8) = some (xs[n.toNat - 1]'(by omega)) := by
  have hsub : (n - 1 : BitVec 64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hpos)]
    rfl
  have hmul : ((n - 1 : BitVec 64) * 8) = BitVec.ofNat 64 (8 * (n.toNat - 1)) := by
    bv_omega
  rw [hmul]
  exact loadVal_array64 (by omega) hm

@[scoped c0_load] public theorem ffi_load_mpz_meta {o : LcnfObj} (htag : o.tag = mpzTag)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem o ⋆ R) m) :
    loadVal m i64 (o.addr + 8) = some o.mpzMeta := by
  rw [lcnfObjMem_mpz_eq htag] at hm
  have hm1 : m =*> cell64 (o.addr + 8#64) o.mpzMeta := by framecalc [-FC.cell64_eq_bytes]
  exact loadVal_cell64 hm1.choose_spec

/-! ## 2. Shared Bump-Arena, `ByteArray`, and Sentineled-`Nat` Helpers -/

public theorem ffi_sub_rem (st : RtC0State) :
    (2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat) % 2 ^ 64 = st.rem := by
  have := st.curLeEnd
  have := st.hdr.s_end.isLt
  unfold RtC0State.rem; omega

public theorem ffi_ba_sz_mask_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat = baAllocBytes len.toNat := by
  have hcap : len.toNat ≤ 268435416 := by unfold ffiBaMaxCap at h; exact h
  have hsum : (24 + len + 7 : BitVec 64).toNat = 24 + len.toNat + 7 := by
    have hlt1 : 24 + len.toNat < 2 ^ 64 := by omega
    have hlt2 : 24 + len.toNat + 7 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl,
      show (7 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl,
    bv64_and_not7_toNat, hsum]
  unfold baAllocBytes align8
  omega

public theorem ffi_ba_sz_mask_lt (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
  rw [ffi_ba_sz_mask_toNat len h]
  unfold baAllocBytes align8 ffiBaMaxCap at *
  omega

public theorem ffi_ba_wrap_sz_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64).toNat +
      (16 : BitVec 64).toNat) % 2 ^ 64 = baAllocBytes len.toNat + 16 := by
  have hlt : baAllocBytes len.toNat + 16 < 2 ^ 64 := by
    unfold baAllocBytes align8 ffiBaMaxCap at *; omega
  rw [ffi_ba_sz_mask_toNat len h, show (16 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt]

public theorem ffi_ba_alloc_bytes_bounds (len : Nat) (h : len ≤ ffiBaMaxCap) :
    rtMinObjBytes ≤ baAllocBytes len ∧ baAllocBytes len < rtMaxObjBytes ∧
    24 ≤ baAllocBytes len ∧ baAllocBytes len ≤ 2 ^ 64 ∧
    baAllocBytes len ≤ 268435448 := by
  unfold baAllocBytes align8 ffiBaMaxCap rtMinObjBytes rtMaxObjBytes at *
  omega

public theorem ffi_rtC0Inv_withEnd_eq {rt : BitVec 64} {st : RtC0State} {wptr wend : BitVec 64}
    {wcap tailPad : Nat} {hle : st.hdr.s_cur.toNat ≤ wptr.toNat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsplit : region st.hdr.s_cur st.rem =
      (region (st.withEnd wptr hle).hdr.s_cur (st.withEnd wptr hle).rem ⋆
        region wptr wcap ⋆ region wend tailPad))
    (hm : (array64 rt st.extraArgs ⋆
      array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
      array64 (rt + 33024#64) st.freeList ⋆
      LcnfC0Rt.At rt (st.withEnd wptr hle).hdr ⋆
      array64 st.hdr.s_work st.workBuf ⋆
      smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
      largeFreeList st.hdr.s_large_free st.largeNodes ⋆
      region st.hdr.s_cur st.rem ⋆ R) m) :
    (rtC0Inv rt (st.withEnd wptr hle) ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m := by
  rw [hsplit] at hm
  unfold rtC0Inv
  change (array64 rt st.extraArgs ⋆
    array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆
    LcnfC0Rt.At rt (st.withEnd wptr hle).hdr ⋆
    array64 st.hdr.s_work st.workBuf ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆
    region (st.withEnd wptr hle).hdr.s_cur (st.withEnd wptr hle).rem ⋆
    region wptr wcap ⋆ region wend tailPad ⋆ R) m
  exact sep_ac hm

public theorem ffi_nat_nlimbs_bv (len : BitVec 64) :
    ((len >>> 3) + 1 : BitVec 64) = BitVec.ofNat 64 (natSLimbCount len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 ^ 3 : Nat) = 8 from rfl, BitVec.toNat_ofNat]
  change (len.toNat / 8 + 1) % 2 ^ 64 = natSLimbCount len.toNat % 2 ^ 64
  have hl : len.toNat / 8 + 1 < 2 ^ 64 := by have := len.isLt; omega
  unfold natSLimbCount
  rw [Nat.mod_eq_of_lt hl]

public theorem ffi_nat_sz_bv (len : BitVec 64) (hmax : len.toNat ≤ ffiNatMaxBytes)
    (hgt : 7 < len.toNat) :
    (16 + 8 * ((len >>> 3) + 1) : BitVec 64) = BitVec.ofNat 64 (natSAllocBytes len.toNat) := by
  have hszEq : natSAllocBytes len.toNat = 16 + 8 * natSLimbCount len.toNat := by
    unfold natSAllocBytes; rw [ite_eq_right (by omega)]
  rw [ffi_nat_nlimbs_bv, hszEq]
  have hsz64 : 16 + 8 * natSLimbCount len.toNat < 2 ^ 64 := by
    unfold natSLimbCount ffiNatMaxBytes at *; omega
  change (16#64 : BitVec 64) + 8#64 * BitVec.ofNat 64 (natSLimbCount len.toNat) =
    BitVec.ofNat 64 (16 + 8 * natSLimbCount len.toNat)
  bv_omega

public theorem ffi_nat_sz_rhs_eq (len : BitVec 64)
    (hmax : len.toNat ≤ ffiNatMaxBytes) (hgt : 7 < len.toNat) :
    ((16 : BitVec 64).toNat + (8 : BitVec 64).toNat *
      ((len.toNat / 2 ^ (OfNat.ofNat 3 : Nat) + (1 : BitVec 64).toNat) % 2 ^ 64)) % 2 ^ 64 =
      natSAllocBytes len.toNat := by
  have hnl : len.toNat / 8 + 1 < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  have hsz : 16 + 8 * (len.toNat / 8 + 1) < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  change (16 + 8 * ((len.toNat / 8 + 1) % 2 ^ 64)) % 2 ^ 64 = natSAllocBytes len.toNat
  unfold natSAllocBytes natSLimbCount
  rw [ite_eq_right (by omega : ¬ len.toNat ≤ 7), Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hsz]

public theorem ffi_nat_wrap_sz_rhs_eq (len : BitVec 64)
    (hmax : len.toNat ≤ ffiNatMaxBytes) (hgt : 7 < len.toNat) :
    ((16 : BitVec 64).toNat + (8 : BitVec 64).toNat *
      ((len.toNat / 2 ^ (OfNat.ofNat 3 : Nat) + (1 : BitVec 64).toNat) % 2 ^ 64) +
      (16 : BitVec 64).toNat) % 2 ^ 64 =
      natSAllocBytes len.toNat + 16 := by
  have hnl : len.toNat / 8 + 1 < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  have hsz : 16 + 8 * (len.toNat / 8 + 1) + 16 < 2 ^ 64 := by
    unfold ffiNatMaxBytes at hmax; omega
  change (16 + 8 * ((len.toNat / 8 + 1) % 2 ^ 64) + 16) % 2 ^ 64 = natSAllocBytes len.toNat + 16
  unfold natSAllocBytes natSLimbCount
  rw [ite_eq_right (by omega : ¬ len.toNat ≤ 7), Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hsz]

public theorem ffi_wp_load_rt_cur {rs Γ Q X m} {a : Arg Val i64} {rt : BitVec 64}
    {st : RtC0State} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = rt + 33552) (hm : (rtC0Inv rt st ⋆ R) m)
    (hk : wp Γ Q X (k st.hdr.s_cur) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨st.hdr.s_cur, ha ▸ ffi_load_rt_cur hm, hk⟩

public theorem ffi_wp_load_rt_end {rs Γ Q X m} {a : Arg Val i64} {rt : BitVec 64}
    {st : RtC0State} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = rt + 33560) (hm : (rtC0Inv rt st ⋆ R) m)
    (hk : wp Γ Q X (k st.hdr.s_end) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨st.hdr.s_end, ha ▸ ffi_load_rt_end hm, hk⟩

public theorem ffi_wp_load_scratch {rs Γ Q X m} {a : Arg Val i64} {rt scr : BitVec 64}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = rt + 33672) (hm : (cell64 (rt + 33672#64) scr ⋆ R) m)
    (hk : wp Γ Q X (k scr) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨scr, ha ▸ ffi_load_scratch hm, hk⟩

public theorem ffi_wp_load_scratch_cap {rs Γ Q X m} {a : Arg Val i64} {rt cap : BitVec 64}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = rt + 33680) (hm : (cell64 (rt + 33680#64) cap ⋆ R) m)
    (hk : wp Γ Q X (k cap) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨cap, ha ▸ ffi_load_scratch_cap hm, hk⟩

public theorem ffi_wp_load_ba_len {rs Γ Q X m} {a : Arg Val i64} {baObj : LcnfObj}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (hm : (lcnfObjMem baObj ⋆ R) m) (hc : BaCanon baObj) (ha : a.val = baObj.addr + 8)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 baObj.scalarData.length)) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨BitVec.ofNat 64 baObj.scalarData.length, ha ▸ ffi_load_ba_len hc hm, hk⟩

public theorem ffi_wp_load_mpz_meta {rs Γ Q X m} {a : Arg Val i64} {o : LcnfObj}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs}
    (hm : (lcnfObjMem o ⋆ R) m) (htag : o.tag = mpzTag) (ha : a.val = o.addr + 8)
    (hk : wp Γ Q X (k o.mpzMeta) m) : wp Γ Q X (.load i64 a k) m :=
  ⟨o.mpzMeta, ha ▸ ffi_load_mpz_meta htag hm, hk⟩

public theorem ffi_wp_store_array64_zero {rs Γ Q X m} {v : Arg Val i64} {a : Arg Val i64}
    {val addr : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hv : v.val = val) (ha : a.val = addr)
    (hm : (array64 addr xs ⋆ R) m) (h0 : 0 < xs.length)
    (hk : ∀ m', (array64 addr (xs.set 0 val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  FC.Head.head_wp_store hv ha (ffi_store_array64_zero val hm h0) hk

public meta section
private partial def ffiSepLeaves (e : Lean.Expr) : List Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    let n := e.getAppNumArgs
    ffiSepLeaves (e.getArg! (n - 2)) ++ ffiSepLeaves (e.getArg! (n - 1))
  else [e]

private def mkFfiSepTree (sepFn : Lean.Expr) : List Lean.Expr → Option Lean.Expr
  | [] => none
  | [x] => some x
  | x :: xs => (mkFfiSepTree sepFn xs).map (Lean.mkApp2 sepFn x ·)

private partial def abstractFfiSep (e : Lean.Expr) (xs : Array Lean.Expr) (i : Nat) :
    Lean.Expr × Nat :=
  let e' := e.consumeMData
  if e'.isAppOf ``Std.ExtHashMap.sep && e'.getAppNumArgs ≥ 2 then
    let n := e'.getAppNumArgs
    let fn := e'.appFn!.appFn!
    let (l, i1) := abstractFfiSep (e'.getArg! (n - 2)) xs i
    let (r, i2) := abstractFfiSep (e'.getArg! (n - 1)) xs i1
    (Lean.mkApp2 fn l r, i2)
  else
    (xs[i]!, i + 1)

elab "ffi_sep_hyp" : tactic => Lean.Elab.Tactic.focus <| Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  if ← g.isAssigned then return
  let s0 ← Lean.Elab.Tactic.saveState
  try Lean.Meta.withReducible g.assumption; return catch _ => s0.restore
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``Std.ExtHashMap.sep && ty.getAppNumArgs ≥ 3 do
    Lean.throwError "ffi_sep_hyp: goal is not `(_ ⋆ _) _`"
  let n := ty.getAppNumArgs
  let P := ty.getArg! (n - 3)
  let R := ty.getArg! (n - 2)
  let m := ty.getArg! (n - 1)
  for d in (← Lean.getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let dt := (← Lean.instantiateMVars d.type).consumeMData
    unless dt.isAppOf ``Std.ExtHashMap.sep && dt.getAppNumArgs ≥ 3 do continue
    let dn := dt.getAppNumArgs
    unless ← Lean.Meta.withReducible (Lean.Meta.isDefEq (dt.getArg! (dn - 1)) m) do continue
    let dtPred := dt.appFn!
    let sepFn := dtPred.appFn!.appFn!
    let leaves := ffiSepLeaves dtPred
    let pFn := P.getAppFn.consumeMData
    for idx in [:leaves.length] do
      let lFn := leaves[idx]!.getAppFn.consumeMData
      if lFn.isConst && pFn.isConst && lFn.constName! != pFn.constName! then continue
      let s ← Lean.Elab.Tactic.saveState
      try
        if ← Lean.Meta.withReducible (Lean.Meta.isDefEq leaves[idx]! P) then
          if let some R' := mkFfiSepTree sepFn (leaves.eraseIdx idx) then
            if ← Lean.Meta.withReducible (Lean.Meta.isDefEq R R') then
              let leavesArr := leaves.toArray
              let leafTys ← leavesArr.mapM fun e => (Lean.Meta.inferType e : Lean.Meta.MetaM _)
              let decls := leafTys.mapIdx fun i t =>
                (Lean.Name.mkSimple s!"_fsep{i}", fun _ => pure t)
              let eqProof? ← Lean.Meta.withLocalDeclsD decls fun xs => do
                let (absDt, _) := abstractFfiSep dtPred xs 0
                let some absR := mkFfiSepTree sepFn (xs.toList.eraseIdx idx) | return none
                let absTarget := Lean.mkApp2 sepFn xs[idx]! absR
                let eqGoal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq absDt absTarget)
                Lean.Elab.Tactic.setGoals [eqGoal.mvarId!]
                Lean.Elab.Tactic.evalTactic (← `(tactic| ac_rfl))
                if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then
                  let lam ← Lean.Meta.mkLambdaFVars xs (← Lean.instantiateMVars eqGoal)
                  return some (Lean.mkAppN lam leavesArr)
                return none
              if let some eqProof := eqProof? then
                let prf ← Lean.Meta.mkAppM ``LeanQbe.T.sep_cast #[Lean.mkFVar d.fvarId, eqProof]
                if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) (← g.getType) then
                  g.assign prf
                  Lean.Elab.Tactic.setGoals []
                  return
      catch _ => pure ()
      s.restore
  Lean.throwError "ffi_sep_hyp: no matching separation conjunct"

macro "ffi_addr_rfl" : tactic =>
  `(tactic| (dsimp only [Arg.val, Prod.fst]; all_goals with_reducible rfl))

macro "ffi_hstep_mem" : tactic =>
  `(tactic| (first
    | (apply ffi_wp_load_rt_cur; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_rt_end; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_scratch; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_scratch_cap; (focus ffi_addr_rfl); (focus ffi_sep_hyp))
    | (apply ffi_wp_load_ba_len; (focus ffi_sep_hyp); (focus assumption); (focus ffi_addr_rfl))
    | (apply ffi_wp_load_mpz_meta; (focus ffi_sep_hyp); (focus assumption); (focus ffi_addr_rfl))
    | (apply ffi_wp_store_array64_zero; (focus ffi_addr_rfl); (focus ffi_addr_rfl);
        (focus ffi_sep_hyp); (focus assumption); intro m' hm')))

private partial def ffiStepsLoop (fuel : Nat) : Lean.Elab.Tactic.TacticM Unit := do
  if fuel = 0 then return
  let mut out : Array Lean.MVarId := #[]
  for g in ← Lean.Elab.Tactic.getUnsolvedGoals do
    if ← g.isAssigned then continue
    Lean.Elab.Tactic.setGoals [g]
    match ← FC.HeadCore.headStepOnceRes {} with
    | .progressed =>
      ffiStepsLoop (fuel - 1)
      out := out ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
    | .stuck => out := out.push (← FC.Head.normStoppedGoal g)
    | .memFailed _ =>
      let g ← FC.Head.normStoppedGoal g
      Lean.Elab.Tactic.setGoals [g]
      let s ← Lean.Elab.Tactic.saveState
      try
        Lean.Elab.Tactic.evalTactic (← `(tactic| ffi_hstep_mem))
        ffiStepsLoop (fuel - 1)
        out := out ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
      catch _ =>
        s.restore
        out := out.push g
  Lean.Elab.Tactic.setGoals out.toList

elab "ffi_hsteps" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| try change LeanQbe.T.wp _ _ _ _ _))
  ffiStepsLoop 10000
end

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
